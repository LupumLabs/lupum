import Minerva.Verification.Issy.LifecycleLoans

/-! Retained unrelated frames through the imported lifecycle accessor bodies.
The derived child keeps its actual suspended-parent chain. This restricted
interpreter correspondence does not identify a native writer argument. -/

namespace Minerva.Verification.Issy.LifecycleLoanFrames

open BorrowLoans
open Issy.Lifecycle.ReferenceBodies

variable {A : Type}

def loan (offset index : Nat) : LoanId := ⟨offset + index⟩

/-- The finite accessor run reserves this block; failed bounded scans are not absence. -/
structure FrameOK (offset : Nat) (frame : Context A) : Prop where
  counter : frame.next = offset
  receiver : getLocal 1 frame.locals = none
  destination : getLocal 3 frame.locals = none
  clean : ∀ index, index < 7 → ∀ value ∈ values frame,
    hasId (loan offset index) value = false

/-- The caller already owns the receiver and cell borrows; this run creates only their children. -/
def entry (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { locals := [(1, .mutable (loan offset 0)
      (LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom before)) c b)), (3, .bottom)] ++ frame.locals
    callers := frame.callers
    dummies := frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 2 }

private def retained (offset : Nat) (i s c b : A) (child : Value A) : List (Value A) :=
  [.bottom,
    .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, .loan (loan offset 2), .atom b]),
    .mutable (loan offset 5) child, .bottom, .mutable (loan offset 4) (.loan (loan offset 5)),
    .bottom, .bottom, .bottom,
    .mutable (loan offset 2) (.record borrowedType [.mutable (loan offset 1) (.loan (loan offset 3)), .atom c]),
    .mutable (loan offset 3) (.loan (loan offset 4)), .bottom, .bottom, .bottom]

/-- The actual returned child remains in local 3; its parent loans remain in dummy bindings. -/
def current (offset : Nat) (i s value c b : A) (frame : Context A) : Context A :=
  { locals := [(1, .bottom), (3, .mutable (loan offset 6) (.atom value))] ++ frame.locals
    callers := frame.callers
    dummies := retained offset i s c b (.loan (loan offset 6)) ++ frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 7 }

/-- Only the child has ended: its latest scalar is back inside parent 5. -/
def childReleased (offset : Nat) (i s value c b : A) (frame : Context A) : Context A :=
  { locals := [(1, .bottom), (3, .bottom)] ++ frame.locals
    callers := frame.callers
    dummies := retained offset i s c b (.atom value) ++ frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 7 }

def parentContinuation (offset : Nat) : List LoanId :=
  [loan offset 5, loan offset 4, loan offset 3, loan offset 2, loan offset 0]

/-- The receiver is restored; the original resource borrow 1 is still outstanding. -/
def restored (offset : Nat) (i s value c b : A) (frame : Context A) : Context A :=
  { locals := [(1, .bottom), (3, .bottom)] ++ frame.locals
    callers := frame.callers
    dummies := List.replicate 13 .bottom ++ frame.dummies
    roots := [LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom value)) c b,
      .loan (loan offset 1)] ++ frame.roots
    next := offset + 7 }

private theorem loan_eq (offset first second : Nat) :
    loan offset first = loan offset second ↔ first = second := by
  simp [loan]

private theorem loan_beq (offset first second : Nat) :
    (loan offset first == loan offset second) = decide (first = second) := by
  change decide (offset + first = offset + second) = _
  simp only [Nat.add_left_cancel_iff]

private theorem id_beq (first second : LoanId) :
    (first == second) = decide (first = second) := by
  cases first with | mk first =>
    cases second with | mk second =>
      change decide (first = second) = decide (LoanId.mk first = LoanId.mk second)
      simp only [LoanId.mk.injEq]

private def idTest (id : LoanId) : Value A → Bool := fun value => match value with
  | .mutable found _ | .reserved found | .loan found | .shared found _ => found == id
  | _ => false

private theorem mapM_pairs {B C : Type} (xs : List B) (f : B → Option (B × List C))
    (same : ∀ x ∈ xs, f x = some (x, [])) :
    xs.mapM f = some (xs.map fun x => (x, ([] : List C))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, same x (by simp),
      ih (fun y member => same y (by simp [member])), List.map_cons]
    rfl

private theorem pairs_fst {B C : Type} (xs : List B) :
    ((xs.map fun x => (x, ([] : List C))).map Prod.fst) = xs := by
  induction xs <;> simp_all

private theorem pairs_snd {B C : Type} (xs : List B) :
    ((xs.map fun x => (x, ([] : List C))).map Prod.snd).flatten = [] := by
  induction xs <;> simp_all

private theorem flatten_empty {B C : Type} (xs : List B) :
    (xs.map fun _ => ([] : List C)).flatten = [] := by
  induction xs <;> simp_all

private theorem rewriteLocals_nil (enter : Bool) (edit : Edit A) :
    rewriteLocals enter edit [] = some ([], []) := rfl

attribute [local simp] flatten_empty rewriteLocals_nil

private theorem scan_locals (id : LoanId) (edit : Edit A)
    (miss : ∀ value, idTest id value = false → edit value = none)
    (enter : Bool) (locals : Locals A)
    (clean : ∀ pair ∈ locals, hasId id pair.2 = false) :
    rewriteLocals enter edit locals = some (locals, []) := by
  have mapped := mapM_pairs locals
    (fun (key, value) => do
      let (next, found) ← rewrite enter edit 64 value
      pure ((key, next), found)) (by
        intro pair member
        have absent : contains (idTest id) 64 pair.2 = false := clean pair member
        have same := rewrite_of_contains_false (idTest id) edit miss enter 64 pair.2 absent
        simp [same])
  unfold rewriteLocals
  rw [mapped]
  change some (((locals.map fun x => (x, ([] : List (Value A)))).map Prod.fst),
    ((locals.map fun x => (x, ([] : List (Value A)))).map Prod.snd).flatten) = _
  rw [pairs_fst, pairs_snd]

private theorem scan_frame (offset : Nat) (frame : Context A) (allowed : FrameOK offset frame)
    (index : Nat) (within : index < 7) (edit : Edit A)
    (miss : ∀ value, idTest (loan offset index) value = false → edit value = none) (enter : Bool) :
    rewriteLocals enter edit frame.locals = some (frame.locals, []) ∧
    frame.callers.mapM (rewriteLocals enter edit) =
      some (frame.callers.map fun locals => (locals, ([] : List (Value A)))) ∧
    frame.dummies.mapM (rewrite enter edit 64) =
      some (frame.dummies.map fun value => (value, ([] : List (Value A)))) ∧
    frame.roots.mapM (rewrite enter edit 64) =
      some (frame.roots.map fun value => (value, ([] : List (Value A)))) := by
  have clean := allowed.clean index within
  have mapAll {B : Type} (xs : List B) (f : B → Option (B × List (Value A)))
      (same : ∀ x ∈ xs, f x = some (x, [])) :
      xs.mapM f = some (xs.map fun x => (x, ([] : List (Value A)))) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons, same x (by simp), ih (fun y h => same y (by simp [h]))]
  refine ⟨scan_locals _ edit miss enter frame.locals ?_, ?_, ?_, ?_⟩
  · intro pair member
    exact clean pair.2 (by simp only [values, List.mem_append, List.mem_map]; aesop)
  · apply mapAll
    intro locals member
    apply scan_locals _ edit miss enter locals
    intro pair inside
    exact clean pair.2 (by simp only [values, List.mem_append, List.mem_map, List.mem_flatten]; aesop)
  · apply mapAll
    intro value member
    exact rewrite_of_contains_false (idTest _) edit miss enter 64 value
      (clean value (by simp [values, member]))
  · apply mapAll
    intro value member
    exact rewrite_of_contains_false (idTest _) edit miss enter 64 value
      (clean value (by simp [values, member]))

private theorem frame_absent (offset : Nat) (frame : Context A) (allowed : FrameOK offset frame)
    (index : Nat) (within : index < 7) :
    frame.locals.any (fun pair => hasId (loan offset index) pair.2) = false ∧
    frame.callers.any (fun locals => locals.any (fun pair => hasId (loan offset index) pair.2)) = false ∧
    frame.dummies.any (hasId (loan offset index)) = false ∧
    frame.roots.any (hasId (loan offset index)) = false := by
  have clean := allowed.clean index within
  simp only [List.any_eq_false, Bool.not_eq_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pair member
    exact clean pair.2 (by simp only [values, List.mem_append, List.mem_map]; aesop)
  · intro locals member pair inside
    exact clean pair.2 (by simp only [values, List.mem_append, List.mem_map, List.mem_flatten]; aesop)
  · intro value member
    exact clean value (by simp [values, member])
  · intro value member
    exact clean value (by simp [values, member])

private theorem projected_absent (offset : Nat) (frame : Context A) (allowed : FrameOK offset frame)
    (index : Nat) (within : index < 7) :
    (frame.locals.map Prod.snd).any (hasId (loan offset index)) = false ∧
    (frame.callers.map (List.map Prod.snd)).flatten.any (hasId (loan offset index)) = false ∧
    frame.dummies.any (hasId (loan offset index)) = false ∧
    frame.roots.any (hasId (loan offset index)) = false := by
  obtain ⟨locals, callers, dummies, roots⟩ := frame_absent offset frame allowed index within
  refine ⟨?_, ?_, dummies, roots⟩
  · rw [List.any_map]
    exact locals
  · rw [List.any_flatten, List.any_map]
    simpa only [Function.comp_def, List.any_map] using callers

private theorem rewriteLocals_cons (enter : Bool) (edit : Edit A)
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

private def takeShared (id : LoanId) : Edit A := fun value => match value with
  | .shared found child => if found = id then some (.loan id, child) else none
  | _ => none

private def activateReserved (id : LoanId) (payload : Value A) : Edit A := fun value => match value with
  | .reserved found => if found = id then some (.mutable id payload, value) else none
  | _ => none

private def takeMutable (id : LoanId) : Edit A := fun value => match value with
  | .mutable found child => if found = id then some (.bottom, child) else none
  | _ => none

private def giveLoan (id : LoanId) (payload : Value A) : Edit A := fun value => match value with
  | .loan found => if found = id then some (payload, value) else none
  | _ => none

private theorem takeShared_miss (id : LoanId) (value : Value A)
    (absent : idTest id value = false) : takeShared id value = none := by
  cases value <;> simp_all [takeShared, idTest, id_beq]

private theorem activateReserved_miss (id : LoanId) (payload value : Value A)
    (absent : idTest id value = false) : activateReserved id payload value = none := by
  cases value <;> simp_all [activateReserved, idTest, id_beq]

private theorem takeMutable_miss (id : LoanId) (value : Value A)
    (absent : idTest id value = false) : takeMutable id value = none := by
  cases value <;> simp_all [takeMutable, idTest, id_beq]

private theorem giveLoan_miss (id : LoanId) (payload value : Value A)
    (absent : idTest id value = false) : giveLoan id payload value = none := by
  cases value <;> simp_all [giveLoan, idTest, id_beq]

private theorem activate_eq (id : LoanId) (context : Context A) : activate id context = (do
    let (payload, next) ← rewriteUnique true (takeShared id) context
    if hasLoan payload || hasBottomOrReservation payload then none else do
      let (_, next) ← rewriteUnique true (activateReserved id payload) next
      pure next) := rfl

private theorem endBorrow_eq (id : LoanId) (context : Context A) : endBorrow id context = (do
    let (payload, next) ← rewriteUnique false (takeMutable id) context
    if hasLoan payload || hasBottomOrReservation payload then none else do
      let (_, next) ← rewriteUnique true (giveLoan id payload) next
      pure next) := rfl

private theorem take_bottom (id : LoanId) (fuel : Nat) :
    rewrite false (takeMutable (A := A) id) (fuel + 1) .bottom = some (.bottom, []) := rfl

private theorem take_atom (id : LoanId) (fuel : Nat) (value : A) :
    rewrite false (takeMutable id) (fuel + 1) (.atom value) = some (.atom value, []) := rfl

private theorem take_loan (id found : LoanId) (fuel : Nat) :
    rewrite false (takeMutable (A := A) id) (fuel + 1) (.loan found) = some (.loan found, []) := rfl

private theorem take_mutable (id found : LoanId) (fuel : Nat) (value : Value A) :
    rewrite false (takeMutable id) (fuel + 1) (.mutable found value) =
      if found = id then some (.bottom, [value]) else some (.mutable found value, []) := by
  by_cases same : found = id
  · simp only [rewrite, takeMutable, same, ↓reduceIte]
  · simp only [rewrite, takeMutable, same, ↓reduceIte, Bool.false_eq_true, Option.pure_def]

private theorem take_record (id : LoanId) (fuel declaration : Nat) (fields : List (Value A)) :
    rewrite false (takeMutable id) (fuel + 1) (.record declaration fields) = (do
      let changed ← fields.mapM (rewrite false (takeMutable id) fuel)
      pure (.record declaration (changed.map Prod.fst), (changed.map Prod.snd).flatten)) := rfl

private theorem give_bottom (id : LoanId) (payload : Value A) (fuel : Nat) :
    rewrite true (giveLoan id payload) (fuel + 1) .bottom = some (.bottom, []) := rfl

private theorem give_atom (id : LoanId) (payload : Value A) (fuel : Nat) (value : A) :
    rewrite true (giveLoan id payload) (fuel + 1) (.atom value) = some (.atom value, []) := rfl

private theorem give_loan (id found : LoanId) (payload : Value A) (fuel : Nat) :
    rewrite true (giveLoan id payload) (fuel + 1) (.loan found) =
      if found = id then some (payload, [.loan found]) else some (.loan found, []) := by
  by_cases same : found = id
  · simp only [rewrite, giveLoan, same, ↓reduceIte]
  · simp only [rewrite, giveLoan, same, ↓reduceIte, Option.pure_def]

private theorem give_mutable (id found : LoanId) (payload value : Value A) (fuel : Nat) :
    rewrite true (giveLoan id payload) (fuel + 1) (.mutable found value) = (do
      let (next, foundValue) ← rewrite true (giveLoan id payload) fuel value
      pure (.mutable found next, foundValue)) := rfl

private theorem give_record (id : LoanId) (payload : Value A) (fuel declaration : Nat)
    (fields : List (Value A)) :
    rewrite true (giveLoan id payload) (fuel + 1) (.record declaration fields) = (do
      let changed ← fields.mapM (rewrite true (giveLoan id payload) fuel)
      pure (.record declaration (changed.map Prod.fst), (changed.map Prod.snd).flatten)) := rfl

attribute [local simp] take_bottom take_atom take_loan take_mutable take_record
  give_bottom give_atom give_loan give_mutable give_record loan_eq loan_beq


private theorem share_bottom (id : LoanId) (fuel : Nat) :
    rewrite true (takeShared (A := A) id) (fuel + 1) .bottom = some (.bottom, []) := rfl

private theorem share_atom (id : LoanId) (fuel : Nat) (scalar : A) :
    rewrite true (takeShared (A := A) id) (fuel + 1) (.atom scalar) = some ((.atom scalar), []) := rfl

private theorem share_loan (id : LoanId) (fuel : Nat) (found : LoanId) :
    rewrite true (takeShared (A := A) id) (fuel + 1) (.loan found) = some ((.loan found), []) := rfl

private theorem share_record (id : LoanId) (fuel declaration : Nat) (fields : List (Value A)) :
    rewrite true (takeShared id) (fuel + 1) (.record declaration fields) = (do
      let changed ← fields.mapM (rewrite true (takeShared id) fuel)
      pure (.record declaration (changed.map Prod.fst), (changed.map Prod.snd).flatten)) := rfl

private theorem share_mutable (id found : LoanId) (fuel : Nat) (value : Value A) :
    rewrite true (takeShared id) (fuel + 1) (.mutable found value) = (do
      let (next, foundValue) ← rewrite true (takeShared id) fuel value
      pure (.mutable found next, foundValue)) := rfl

private theorem share_reserved (id found : LoanId) (fuel : Nat) :
    rewrite true (takeShared (A := A) id) (fuel + 1) (.reserved found) = some (.reserved found, []) := rfl

private theorem share_shared (id found : LoanId) (fuel : Nat) (value : Value A) :
    rewrite true (takeShared id) (fuel + 1) (.shared found value) =
      if found = id then some (.loan id, [value]) else some (.shared found value, []) := by
  by_cases same : found = id <;> simp only [rewrite, takeShared, same, ↓reduceIte, Option.pure_def]

private theorem reserve_bottom (id : LoanId) (payload : Value A) (fuel : Nat) :
    rewrite true (activateReserved (A := A) id payload) (fuel + 1) .bottom = some (.bottom, []) := rfl

private theorem reserve_atom (id : LoanId) (payload : Value A) (fuel : Nat) (scalar : A) :
    rewrite true (activateReserved (A := A) id payload) (fuel + 1) (.atom scalar) = some ((.atom scalar), []) := rfl

private theorem reserve_loan (id : LoanId) (payload : Value A) (fuel : Nat) (found : LoanId) :
    rewrite true (activateReserved (A := A) id payload) (fuel + 1) (.loan found) = some ((.loan found), []) := rfl

private theorem reserve_record (id : LoanId) (payload : Value A) (fuel declaration : Nat) (fields : List (Value A)) :
    rewrite true (activateReserved id payload) (fuel + 1) (.record declaration fields) = (do
      let changed ← fields.mapM (rewrite true (activateReserved id payload) fuel)
      pure (.record declaration (changed.map Prod.fst), (changed.map Prod.snd).flatten)) := rfl

private theorem reserve_mutable (id found : LoanId) (payload : Value A) (fuel : Nat) (value : Value A) :
    rewrite true (activateReserved id payload) (fuel + 1) (.mutable found value) = (do
      let (next, foundValue) ← rewrite true (activateReserved id payload) fuel value
      pure (.mutable found next, foundValue)) := rfl

private theorem reserve_reserved (id found : LoanId) (payload : Value A) (fuel : Nat) :
    rewrite true (activateReserved id payload) (fuel + 1) (.reserved found) =
      if found = id then some (.mutable id payload, [.reserved found]) else some (.reserved found, []) := by
  by_cases same : found = id <;> simp only [rewrite, activateReserved, same, ↓reduceIte, Option.pure_def]

private theorem reserve_shared (id found : LoanId) (payload value : Value A) (fuel : Nat) :
    rewrite true (activateReserved id payload) (fuel + 1) (.shared found value) = some (.shared found value, []) := rfl

attribute [local simp] share_bottom share_atom share_loan share_reserved share_shared share_record share_mutable
  reserve_bottom reserve_atom reserve_loan reserve_reserved reserve_shared reserve_record reserve_mutable

private def framed (base frame : Context A) : Context A :=
  { locals := base.locals ++ frame.locals
    callers := base.callers ++ frame.callers
    dummies := base.dummies ++ frame.dummies
    roots := base.roots ++ frame.roots
    next := base.next }

private def bare (offset : Nat) : Context A :=
  ⟨[], [], [], [], offset⟩

private theorem rewriteLocals_append (enter : Bool) (edit : Edit A) (first second : Locals A) :
    rewriteLocals enter edit (first ++ second) = (do
      let (left, foundLeft) ← rewriteLocals enter edit first
      let (right, foundRight) ← rewriteLocals enter edit second
      pure (left ++ right, foundLeft ++ foundRight)) := by
  let f : (Nat × Value A) → Option ((Nat × Value A) × List (Value A)) := fun (key, value) => do
    let (next, found) ← rewrite enter edit 64 value
    pure ((key, next), found)
  change (do
    let changed ← (first ++ second).mapM f
    pure (changed.map Prod.fst, (changed.map Prod.snd).flatten)) = (do
      let (left, foundLeft) ← (do
        let changed ← first.mapM f
        pure (changed.map Prod.fst, (changed.map Prod.snd).flatten))
      let (right, foundRight) ← (do
        let changed ← second.mapM f
        pure (changed.map Prod.fst, (changed.map Prod.snd).flatten))
      pure (left ++ right, foundLeft ++ foundRight))
  rw [List.mapM_append]
  cases first.mapM f <;> cases second.mapM f <;>
    simp [List.map_append, List.flatten_append]

private theorem rewriteUnique_framed (offset : Nat) (frame : Context A)
    (allowed : FrameOK offset frame) (index : Nat) (within : index < 7)
    (edit : Edit A) (miss : ∀ value, idTest (loan offset index) value = false → edit value = none)
    (enter : Bool) (base : Context A) :
    rewriteUnique enter edit (framed base frame) =
      (rewriteUnique enter edit base).map (fun result => (result.1, framed result.2 frame)) := by
  obtain ⟨locals, callers, dummies, roots⟩ :=
    scan_frame offset frame allowed index within edit miss enter
  simp only [rewriteUnique, framed, rewriteLocals_append, List.mapM_append,
    locals, callers, dummies, roots]
  cases l : rewriteLocals enter edit base.locals with
  | none => rfl
  | some localResult =>
    rcases localResult with ⟨newLocals, inLocals⟩
    cases c : base.callers.mapM (rewriteLocals enter edit) with
    | none => rfl
    | some newCallers =>
      cases d : base.dummies.mapM (rewrite enter edit 64) with
      | none => rfl
      | some newDummies =>
        cases r : base.roots.mapM (rewrite enter edit 64) with
        | none => rfl
        | some newRoots =>
          simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some,
            List.map_append, List.flatten_append, pairs_fst, pairs_snd, List.append_nil]
          generalize found : inLocals ++ (newCallers.map Prod.snd).flatten ++
            (newDummies.map Prod.snd).flatten ++ (newRoots.map Prod.snd).flatten = all
          cases all with
          | nil => rfl
          | cons value rest => cases rest with
            | nil => rfl
            | cons next tail => rfl

private theorem endBorrow_framed (offset : Nat) (frame : Context A)
    (allowed : FrameOK offset frame) (index : Nat) (within : index < 7) (base : Context A) :
    endBorrow (loan offset index) (framed base frame) =
      (endBorrow (loan offset index) base).map (fun next => framed next frame) := by
  simp only [endBorrow_eq,
    rewriteUnique_framed offset frame allowed index within _ (takeMutable_miss _) false base]
  cases taken : rewriteUnique false (takeMutable (loan offset index)) base with
  | none => rfl
  | some pair =>
    rcases pair with ⟨payload, next⟩
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases blocked : (hasLoan payload || hasBottomOrReservation payload) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [rewriteUnique_framed offset frame allowed index within _ (giveLoan_miss _ _) true next]
      cases rewriteUnique true (giveLoan (loan offset index) payload) next <;> rfl

private theorem restore_framed (offset : Nat) (frame : Context A)
    (allowed : FrameOK offset frame) (indices : List Nat)
    (within : ∀ index ∈ indices, index < 7) (base : Context A) :
    restore (indices.map (loan offset)) (framed base frame) =
      (restore (indices.map (loan offset)) base).map (fun next => framed next frame) := by
  induction indices generalizing base with
  | nil => rfl
  | cons index indices ih =>
    simp only [List.map_cons, restore,
      endBorrow_framed offset frame allowed index (within index (by simp)) base]
    cases ended : endBorrow (loan offset index) base with
    | none => rfl
    | some next => exact ih (fun j member => within j (by simp [member])) next

private def callerLocals (frame : Context A) : Locals A :=
  [(1, .bottom), (3, .bottom)] ++ frame.locals

private def outerStart (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { entry offset i s before c b frame with
    locals := [(1, .mutable (loan offset 0)
      (LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom before)) c b))]
    callers := callerLocals frame :: frame.callers }

private def reserveReady (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { outerStart offset i s before c b frame with
    locals := [(4, .bottom), (3, .bottom), (2, .bottom), (0, .bottom),
      (1, .mutable (loan offset 0)
        (LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom before)) c b))] }

private def outerLocals (offset : Nat) (i s _c b : A) (field : Value A) : Locals A :=
  [(4, .bottom), (3, .bottom), (2, .bottom), (0, .bottom),
    (1, .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, field, .atom b]))]

private def reservedContext (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { locals := (4, .reserved (loan offset 2)) ::
      (outerLocals offset i s c b (.shared (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1) (.atom before), .atom c]))).tail
    callers := callerLocals frame :: frame.callers
    dummies := .bottom :: frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 3 }

private def activationState (offset stage : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  let payload := .record borrowedType [.mutable (loan offset 1) (.atom before), .atom c]
  { locals := [(2, .bottom), (0, .bottom),
      (1, if stage < 2 then .reserved (loan offset 2) else .mutable (loan offset 2) payload)]
    callers := outerLocals offset i s c b
      (if stage < 1 then .shared (loan offset 2) payload else .loan (loan offset 2)) ::
      callerLocals frame :: frame.callers
    dummies := .bottom :: frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 3 }

private theorem activation_shared (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    rewriteUnique true (takeShared (loan offset 2))
        (activationState offset 0 i s before c b frame) =
      some (.record borrowedType [.mutable (loan offset 1) (.atom before), .atom c],
        activationState offset 1 i s before c b frame) := by
  obtain ⟨locals, callers, dummies, roots⟩ := scan_frame offset frame allowed 2 (by decide)
    (takeShared (loan offset 2)) (takeShared_miss _) true
  dsimp only [activationState, outerLocals, callerLocals]
  -- Keep literal stage tests out of the abstract order simplifier.
  simp only [Nat.reduceLT, ↓reduceIte]
  simp [rewriteUnique, rewriteLocals_cons,
    locals, callers, dummies, roots, Function.comp_def]

private theorem activation_reserved (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    rewriteUnique true (activateReserved (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1) (.atom before), .atom c]))
        (activationState offset 1 i s before c b frame) =
      some (.reserved (loan offset 2), activationState offset 2 i s before c b frame) := by
  obtain ⟨locals, callers, dummies, roots⟩ := scan_frame offset frame allowed 2 (by decide)
    (activateReserved (loan offset 2)
      (.record borrowedType [.mutable (loan offset 1) (.atom before), .atom c]))
    (activateReserved_miss _ _) true
  dsimp only [activationState, outerLocals, callerLocals]
  simp only [Nat.reduceLT, ↓reduceIte]
  simp [rewriteUnique, rewriteLocals_cons,
    locals, callers, dummies, roots, Function.comp_def]

private theorem activation_runs (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    activate (loan offset 2) (activationState offset 0 i s before c b frame) =
      some (activationState offset 2 i s before c b frame) := by
  rw [activate_eq, activation_shared offset i s before c b frame allowed]
  simp only [Option.bind_eq_bind, Option.bind_some]
  change (do
    let (_, next) ← rewriteUnique true (activateReserved (loan offset 2)
      (.record borrowedType [.mutable (loan offset 1) (.atom before), .atom c]))
      (activationState offset 1 i s before c b frame)
    pure next) = _
  rw [activation_reserved offset i s before c b frame allowed]
  rfl

private def innerBorrowed (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { activationState offset 2 i s before c b frame with
    locals := [(2, .mutable (loan offset 3) (.atom before)), (0, .bottom),
      (1, .mutable (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1) (.loan (loan offset 3)), .atom c]))]
    dummies := .bottom :: (activationState offset 2 i s before c b frame).dummies
    next := offset + 4 }

private def innerReturning (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { innerBorrowed offset i s before c b frame with
    locals := [(2, .mutable (loan offset 3) (.loan (loan offset 4))),
      (0, .mutable (loan offset 4) (.atom before)),
      (1, .mutable (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1) (.loan (loan offset 3)), .atom c]))]
    dummies := .bottom :: (innerBorrowed offset i s before c b frame).dummies
    next := offset + 5 }

private theorem reserve_fresh (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    fresh (reserveReady offset i s before c b frame) = some (loan offset 2) := by
  have absent := projected_absent offset frame allowed 2 (by decide)
  change (if (values (reserveReady offset i s before c b frame)).any (hasId (loan offset 2))
    then none else some (loan offset 2)) = _
  simp [reserveReady, outerStart, entry, callerLocals, LifecycleLoans.owner, values,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2]
  simp [hasId, contains, children]

private theorem inner_fresh (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    fresh (activationState offset 2 i s before c b frame) = some (loan offset 3) := by
  have absent := projected_absent offset frame allowed 3 (by decide)
  change (if (values (activationState offset 2 i s before c b frame)).any (hasId (loan offset 3))
    then none else some (loan offset 3)) = _
  dsimp only [activationState, outerLocals, callerLocals]
  simp only [Nat.reduceLT, ↓reduceIte]
  simp [values,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2]
  simp [hasId, contains, children]

private theorem inner_return_fresh (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    fresh (innerBorrowed offset i s before c b frame) = some (loan offset 4) := by
  have absent := projected_absent offset frame allowed 4 (by decide)
  change (if (values (innerBorrowed offset i s before c b frame)).any (hasId (loan offset 4))
    then none else some (loan offset 4)) = _
  dsimp only [innerBorrowed, activationState, outerLocals, callerLocals]
  simp only [Nat.reduceLT, ↓reduceIte]
  simp [values,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2]
  simp [hasId, contains, children]

private theorem inner_access (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    access (.deref (.field (.deref (.local 1)) borrowedType 0)) 16
      (activationState offset 0 i s before c b frame) =
      some (.atom before, (fun value => .mutable (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1) value, .atom c])), 1,
        activationState offset 2 i s before c b frame) := by
  change (activate (loan offset 2) (activationState offset 0 i s before c b frame)).bind
    (access (.deref (.field (.deref (.local 1)) borrowedType 0)) 15) = _
  rw [activation_runs offset i s before c b frame allowed]
  rfl

private theorem inner_borrow (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    borrow 2 .mutable (.deref (.field (.deref (.local 1)) borrowedType 0))
      (activationState offset 0 i s before c b frame) =
      some (innerBorrowed offset i s before c b frame) := by
  unfold borrow
  rw [inner_access offset i s before c b frame allowed]
  change (fresh (activationState offset 2 i s before c b frame)).bind _ = _
  rw [inner_fresh offset i s before c b frame allowed]
  rfl

private theorem inner_return_borrow (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    borrow 0 .mutable (.deref (.local 2)) (innerBorrowed offset i s before c b frame) =
      some (innerReturning offset i s before c b frame) := by
  change (fresh (innerBorrowed offset i s before c b frame)).bind _ = _
  rw [inner_return_fresh offset i s before c b frame allowed]
  rfl

private def innerExit (offset : Nat) (i s c b : A) (frame : Context A) : Context A :=
  { locals := outerLocals offset i s c b (.loan (loan offset 2))
    callers := callerLocals frame :: frame.callers
    dummies := [.mutable (loan offset 2)
      (.record borrowedType [.mutable (loan offset 1) (.loan (loan offset 3)), .atom c]),
      .mutable (loan offset 3) (.loan (loan offset 4)), .bottom, .bottom, .bottom] ++ frame.dummies
    roots := [.loan (loan offset 0), .loan (loan offset 1)] ++ frame.roots
    next := offset + 5 }

private theorem inner_tail (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    execute (fun _ _ => none) (borrowed.drop 2)
        (activationState offset 0 i s before c b frame) =
      some (.mutable (loan offset 4) (.atom before), innerExit offset i s c b frame) := by
  change (borrow 2 .mutable (.deref (.field (.deref (.local 1)) borrowedType 0))
    (activationState offset 0 i s before c b frame)).bind _ = _
  rw [inner_borrow offset i s before c b frame allowed]
  change (borrow 0 .mutable (.deref (.local 2)) (innerBorrowed offset i s before c b frame)).bind _ = _
  rw [inner_return_borrow offset i s before c b frame allowed]
  rfl

private theorem inner_runs (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    execute (fun _ _ => none) borrowed
      { activationState offset 0 i s before c b frame with locals := [(1, .reserved (loan offset 2))] } =
      some (.mutable (loan offset 4) (.atom before), innerExit offset i s c b frame) := by
  change execute (fun _ _ => none) (borrowed.drop 2)
    (activationState offset 0 i s before c b frame) = _
  exact inner_tail offset i s before c b frame allowed

private theorem outer_prefix (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    run LifecycleLoans.innerCalls (retiring.take 5) (outerStart offset i s before c b frame) =
      some (reservedContext offset i s before c b frame) := by
  change (borrow 4 .reserved (.field (.deref (.local 1)) retiringType 2)
    (reserveReady offset i s before c b frame)).bind some = _
  have borrowed : borrow 4 .reserved (.field (.deref (.local 1)) retiringType 2)
      (reserveReady offset i s before c b frame) = some (reservedContext offset i s before c b frame) := by
    change (fresh (reserveReady offset i s before c b frame)).bind _ = _
    rw [reserve_fresh offset i s before c b frame allowed]
    rfl
  rw [borrowed]
  rfl

private def outerExit (offset : Nat) (i s c b : A) (frame : Context A) : Context A :=
  { current offset i s c c b frame with
    locals := callerLocals frame
    dummies := (retained offset i s c b (.loan (loan offset 6))).tail ++ frame.dummies }

private def outerChild (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { innerExit offset i s c b frame with
    locals := [(4, .bottom), (3, .mutable (loan offset 4) (.atom before)),
      (2, .bottom), (0, .bottom),
      (1, .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, .loan (loan offset 2), .atom b]))]
    dummies := .bottom :: (innerExit offset i s c b frame).dummies }

private def outerBorrowed (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { outerChild offset i s before c b frame with
    locals := [(4, .bottom), (3, .mutable (loan offset 4) (.loan (loan offset 5))),
      (2, .mutable (loan offset 5) (.atom before)), (0, .bottom),
      (1, .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, .loan (loan offset 2), .atom b]))]
    dummies := .bottom :: (outerChild offset i s before c b frame).dummies
    next := offset + 6 }

private def outerReturnReady (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { outerBorrowed offset i s before c b frame with
    locals := [(2, .mutable (loan offset 5) (.atom before)), (0, .bottom),
      (1, .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, .loan (loan offset 2), .atom b]))]
    dummies := .mutable (loan offset 4) (.loan (loan offset 5)) :: .bottom ::
      (outerBorrowed offset i s before c b frame).dummies }

private def outerReturning (offset : Nat) (i s before c b : A) (frame : Context A) : Context A :=
  { outerReturnReady offset i s before c b frame with
    locals := [(2, .mutable (loan offset 5) (.loan (loan offset 6))),
      (0, .mutable (loan offset 6) (.atom before)),
      (1, .mutable (loan offset 0) (.record retiringType [.atom i, .atom s, .loan (loan offset 2), .atom b]))]
    dummies := .bottom :: (outerReturnReady offset i s before c b frame).dummies
    next := offset + 7 }

private theorem outer_fresh (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    fresh (outerChild offset i s before c b frame) = some (loan offset 5) := by
  have absent := projected_absent offset frame allowed 5 (by decide)
  change (if (values (outerChild offset i s before c b frame)).any (hasId (loan offset 5))
    then none else some (loan offset 5)) = _
  simp [outerChild, innerExit, outerLocals, callerLocals, values,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2]
  simp [hasId, contains, children]

private theorem outer_return_fresh (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    fresh (outerReturnReady offset i s before c b frame) = some (loan offset 6) := by
  have absent := projected_absent offset frame allowed 6 (by decide)
  change (if (values (outerReturnReady offset i s before c b frame)).any (hasId (loan offset 6))
    then none else some (loan offset 6)) = _
  simp [outerReturnReady, outerBorrowed, outerChild, innerExit, outerLocals, callerLocals, values,
    absent.1, absent.2.1, absent.2.2.1, absent.2.2.2]
  simp [hasId, contains, children]

private theorem outer_borrow (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    borrow 2 .mutable (.deref (.local 3)) (outerChild offset i s before c b frame) =
      some (outerBorrowed offset i s before c b frame) := by
  change (fresh (outerChild offset i s before c b frame)).bind _ = _
  rw [outer_fresh offset i s before c b frame allowed]
  rfl

private theorem outer_return_borrow (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    borrow 0 .mutable (.deref (.local 2)) (outerReturnReady offset i s before c b frame) =
      some (outerReturning offset i s before c b frame) := by
  change (fresh (outerReturnReady offset i s before c b frame)).bind _ = _
  rw [outer_return_fresh offset i s before c b frame allowed]
  rfl

private theorem outer_tail (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    execute LifecycleLoans.innerCalls (retiring.drop 5) (reservedContext offset i s before c b frame) =
      some (.mutable (loan offset 6) (.atom before), outerExit offset i s c b frame) := by
  change ((do
    let (result, next) ← execute (fun _ _ => none) borrowed
      { activationState offset 0 i s before c b frame with locals := [(1, .reserved (loan offset 2))] }
    assign 3 result next).bind (execute LifecycleLoans.innerCalls (retiring.drop 6))) = _
  rw [inner_runs offset i s before c b frame allowed]
  change (borrow 2 .mutable (.deref (.local 3)) (outerChild offset i s before c b frame)).bind _ = _
  rw [outer_borrow offset i s before c b frame allowed]
  change (borrow 0 .mutable (.deref (.local 2)) (outerReturnReady offset i s before c b frame)).bind _ = _
  rw [outer_return_borrow offset i s before c b frame allowed]
  rfl

private theorem execute_append (calls : Calls A) (prefixBody suffix : BorrowOrigins.Body)
    (nonempty : suffix ≠ []) (context : Context A) :
    execute calls (prefixBody ++ suffix) context =
      (run calls prefixBody context).bind (execute calls suffix) := by
  induction prefixBody generalizing context with
  | nil => rfl
  | cons instruction rest ih =>
    have tail : rest ++ suffix ≠ [] := by simp [nonempty]
    cases instruction <;> cases remainder : rest ++ suffix <;>
      simp_all [execute, run, step, Option.bind_assoc]

/-- Execute the two emitted accessor bodies; the post-entry context is not a premise. -/
theorem entry_runs (offset : Nat) (i s before c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    run LifecycleLoans.accessorCalls [.call 0 retiringDeclaration 1 3 []]
      (entry offset i s before c b frame) = some (current offset i s before c b frame) := by
  have called : execute LifecycleLoans.innerCalls retiring (outerStart offset i s before c b frame) =
      some (.mutable (loan offset 6) (.atom before), outerExit offset i s c b frame) := by
    rw [← List.take_append_drop 5 retiring,
      execute_append _ _ _ (by simp [retiring]), outer_prefix offset i s before c b frame allowed]
    exact outer_tail offset i s before c b frame allowed
  have stepped : step LifecycleLoans.accessorCalls (.call 0 retiringDeclaration 1 3 [])
      (entry offset i s before c b frame) = some (current offset i s before c b frame) := by
    change (do
      let (result, next) ← execute LifecycleLoans.innerCalls retiring (outerStart offset i s before c b frame)
      assign 3 result next) = _
    rw [called]
    rfl
  change (step LifecycleLoans.accessorCalls (.call 0 retiringDeclaration 1 3 [])
    (entry offset i s before c b frame)).bind some = _
  rw [stepped]
  rfl

theorem write_current (offset : Nat) (i s before target c b : A) (frame : Context A) :
    LifecycleLoans.writeThrough 3 (.atom target) (current offset i s before c b frame) =
      some (current offset i s target c b frame) := rfl

private def childTaken (offset : Nat) (i s value c b : A) : Context A :=
  { current offset i s value c b (bare offset) with locals := [(1, .bottom), (3, .bottom)] }

private theorem take_child (offset : Nat) (i s value c b : A) :
    rewriteUnique false (takeMutable (loan offset 6))
      (current offset i s value c b (bare offset)) =
      some (.atom value, childTaken offset i s value c b) := by
  simp [rewriteUnique, rewriteLocals, current, retained, bare, childTaken]

private theorem give_child (offset : Nat) (i s value c b : A) :
    rewriteUnique true (giveLoan (loan offset 6) (.atom value))
      (childTaken offset i s value c b) =
      some (.loan (loan offset 6), childReleased offset i s value c b (bare offset)) := by
  simp [rewriteUnique, rewriteLocals, current, retained, bare, childTaken, childReleased]

/-- End the returned child without relocating its loan out of the suspended dummy chain. -/
theorem release_current (offset : Nat) (i s value c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    endBorrow (loan offset 6) (current offset i s value c b frame) =
      some (childReleased offset i s value c b frame) := by
  have actual : endBorrow (loan offset 6) (current offset i s value c b (bare offset)) =
      some (childReleased offset i s value c b (bare offset)) := by
    rw [endBorrow_eq, take_child]
    change (do
      let (_, next) ← rewriteUnique true (giveLoan (loan offset 6) (.atom value))
        (childTaken offset i s value c b)
      pure next) = _
    rw [give_child]
    rfl
  change endBorrow (loan offset 6) (framed (current offset i s value c b (bare offset)) frame) = _
  rw [endBorrow_framed offset frame allowed 6 (by decide), actual]
  rfl

/-- Ending the same child again fails even while its parent continuation remains live. -/
theorem released_child_rejected (offset : Nat) (i s value c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    endBorrow (loan offset 6) (childReleased offset i s value c b frame) = none := by
  have actual : endBorrow (loan offset 6) (childReleased offset i s value c b (bare offset)) = none := by
    simp [endBorrow_eq, childReleased, retained, bare, rewriteUnique, rewriteLocals]
  change endBorrow (loan offset 6) (framed (childReleased offset i s value c b (bare offset)) frame) = _
  rw [endBorrow_framed offset frame allowed 6 (by decide), actual]
  rfl

private def cleanup (offset stage : Nat) (i s value c b : A) : Context A :=
  let resource := .record borrowedType [.mutable (loan offset 1) (.atom value), .atom c]
  { locals := [(1, .bottom), (3, .bottom)]
    callers := []
    dummies := [.bottom,
      if stage < 5 then .mutable (loan offset 0)
        (.record retiringType [.atom i, .atom s,
          if stage < 4 then .loan (loan offset 2) else resource, .atom b]) else .bottom,
      if stage < 1 then .mutable (loan offset 5) (.atom value) else .bottom,
      .bottom,
      if stage < 2 then .mutable (loan offset 4)
        (if stage < 1 then .loan (loan offset 5) else .atom value) else .bottom,
      .bottom, .bottom, .bottom,
      if stage < 4 then .mutable (loan offset 2)
        (.record borrowedType [.mutable (loan offset 1)
          (if stage < 3 then .loan (loan offset 3) else .atom value), .atom c]) else .bottom,
      if stage < 3 then .mutable (loan offset 3)
        (if stage < 2 then .loan (loan offset 4) else .atom value) else .bottom,
      .bottom, .bottom, .bottom]
    roots := [if stage < 5 then .loan (loan offset 0)
      else LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom value)) c b,
      .loan (loan offset 1)]
    next := offset + 7 }

private def cleanupTaken (offset stage : Nat) (i s value c b : A) : Context A :=
  let context := cleanup offset stage i s value c b
  let slot := match stage with | 0 => 2 | 1 => 4 | 2 => 9 | 3 => 8 | _ => 1
  { context with dummies := context.dummies.set slot .bottom }

private theorem end_scans (id : LoanId) (payload : Value A) (before taken after : Context A)
    (take : rewriteUnique false (takeMutable id) before = some (payload, taken))
    (safe : (hasLoan payload || hasBottomOrReservation payload) = false)
    (give : rewriteUnique true (giveLoan id payload) taken = some (.loan id, after)) :
    endBorrow id before = some after := by
  rw [endBorrow_eq, take]
  simp only [Option.bind_eq_bind, Option.bind_some, safe, Bool.false_eq_true, ↓reduceIte]
  rw [give]
  rfl

private theorem cleanup_five (offset : Nat) (i s value c b : A) :
    endBorrow (loan offset 5) (cleanup offset 0 i s value c b) =
      some (cleanup offset 1 i s value c b) := by
  apply end_scans (loan offset 5) (.atom value)
    (cleanup offset 0 i s value c b) (cleanupTaken offset 0 i s value c b)
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]
  · rfl
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]

private theorem cleanup_four (offset : Nat) (i s value c b : A) :
    endBorrow (loan offset 4) (cleanup offset 1 i s value c b) =
      some (cleanup offset 2 i s value c b) := by
  apply end_scans (loan offset 4) (.atom value)
    (cleanup offset 1 i s value c b) (cleanupTaken offset 1 i s value c b)
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]
  · rfl
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]

private theorem cleanup_three (offset : Nat) (i s value c b : A) :
    endBorrow (loan offset 3) (cleanup offset 2 i s value c b) =
      some (cleanup offset 3 i s value c b) := by
  apply end_scans (loan offset 3) (.atom value)
    (cleanup offset 2 i s value c b) (cleanupTaken offset 2 i s value c b)
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]
  · rfl
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]

private theorem cleanup_two (offset : Nat) (i s value c b : A) :
    endBorrow (loan offset 2) (cleanup offset 3 i s value c b) =
      some (cleanup offset 4 i s value c b) := by
  apply end_scans (loan offset 2) (.record borrowedType [.mutable (loan offset 1) (.atom value), .atom c])
    (cleanup offset 3 i s value c b) (cleanupTaken offset 3 i s value c b)
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]
  · rfl
  · dsimp only [cleanupTaken, cleanup, List.set]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]

private theorem cleanup_zero (offset : Nat) (i s value c b : A) :
    endBorrow (loan offset 0) (cleanup offset 4 i s value c b) =
      some (cleanup offset 5 i s value c b) := by
  apply end_scans (loan offset 0) (LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom value)) c b)
    (cleanup offset 4 i s value c b) (cleanupTaken offset 4 i s value c b)
  · dsimp only [cleanupTaken, cleanup, List.set, LifecycleLoans.owner]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]
  · rfl
  · dsimp only [cleanupTaken, cleanup, List.set, LifecycleLoans.owner]
    simp only [Nat.reduceLT, ↓reduceIte]
    simp [rewriteUnique, rewriteLocals]

/-- Ordered parent cleanup restores the receiver, leaving the original cell borrow outstanding. -/
theorem restore_parents (offset : Nat) (i s value c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    restore (parentContinuation offset) (childReleased offset i s value c b frame) =
      some (restored offset i s value c b frame) := by
  have actual : restore (parentContinuation offset) (cleanup offset 0 i s value c b) =
      some (cleanup offset 5 i s value c b) := by
    simp only [parentContinuation, restore, cleanup_five, cleanup_four,
      cleanup_three, cleanup_two, cleanup_zero, Option.bind_eq_bind, Option.bind_some]
  change restore ([5, 4, 3, 2, 0].map (loan offset))
    (framed (cleanup offset 0 i s value c b) frame) = _
  rw [restore_framed offset frame allowed [5, 4, 3, 2, 0]
    (by intro j h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)]
  rw [show restore ([5, 4, 3, 2, 0].map (loan offset)) (cleanup offset 0 i s value c b) =
    some (cleanup offset 5 i s value c b) from actual]
  rfl

theorem restored_child_rejected (offset : Nat) (i s value c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    endBorrow (loan offset 6) (restored offset i s value c b frame) = none := by
  have actual : endBorrow (loan offset 6) (restored offset i s value c b (bare offset)) = none := by
    simp [endBorrow_eq, restored, bare, LifecycleLoans.owner, rewriteUnique, rewriteLocals,
      List.replicate_succ]
  change endBorrow (loan offset 6) (framed (restored offset i s value c b (bare offset)) frame) = _
  rw [endBorrow_framed offset frame allowed 6 (by decide), actual]
  rfl

theorem current_child (offset : Nat) (i s value c b : A) (frame : Context A) :
    getLocal 3 (current offset i s value c b frame).locals =
      some (.mutable (loan offset 6) (.atom value)) := rfl

theorem current_frame (offset : Nat) (i s value c b : A) (frame : Context A) :
    (current offset i s value c b frame).locals.drop 2 = frame.locals ∧
    (current offset i s value c b frame).callers = frame.callers ∧
    (current offset i s value c b frame).dummies.drop 13 = frame.dummies ∧
    (current offset i s value c b frame).roots.drop 2 = frame.roots := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem childReleased_frame (offset : Nat) (i s value c b : A) (frame : Context A) :
    (childReleased offset i s value c b frame).locals.drop 2 = frame.locals ∧
    (childReleased offset i s value c b frame).callers = frame.callers ∧
    (childReleased offset i s value c b frame).dummies.drop 13 = frame.dummies ∧
    (childReleased offset i s value c b frame).roots.drop 2 = frame.roots := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem restored_frame (offset : Nat) (i s value c b : A) (frame : Context A) :
    (restored offset i s value c b frame).locals.drop 2 = frame.locals ∧
    (restored offset i s value c b frame).callers = frame.callers ∧
    (restored offset i s value c b frame).dummies.drop 13 = frame.dummies ∧
    (restored offset i s value c b frame).roots.drop 2 = frame.roots := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem restored_roots (offset : Nat) (i s value c b : A) (frame : Context A) :
    (restored offset i s value c b frame).roots =
      [LifecycleLoans.owner i s (.mutable (loan offset 1) (.atom value)) c b,
        .loan (loan offset 1)] ++ frame.roots := rfl

private theorem site_absent (id : LoanId) (fuel : Nat) (value : Value A)
    (absent : contains (idTest id) fuel value = false) : site id fuel value = none := by
  induction fuel generalizing value with
  | zero => simp [contains] at absent
  | succ fuel ih =>
    have top : idTest id value = false := (Bool.or_eq_false_iff.mp absent).1
    have below : ∀ child ∈ children value, contains (idTest id) fuel child = false := by
      simpa only [List.any_eq_false, Bool.not_eq_true] using (Bool.or_eq_false_iff.mp absent).2
    cases value with
    | bottom | atom _ | reserved _ => rfl
    | loan found => simp_all [idTest, id_beq, site]
    | shared found child =>
      have childEq := ih child (below child (by simp [children]))
      simp_all [idTest, id_beq, site]
    | mutable found child =>
      have childEq := ih child (below child (by simp [children]))
      simp [site, childEq]
    | record declaration fields =>
      have all (xs : List (Value A)) (start : Nat)
          (clean : ∀ child ∈ xs, contains (idTest id) fuel child = false) :
          siteFields (site id fuel) declaration start xs = none := by
        induction xs generalizing start with
        | nil => rfl
        | cons child rest induct =>
          simp [siteFields, ih child (clean child (by simp)),
            induct (start + 1) (fun v h => clean v (by simp [h]))]
      exact all fields 0 (by simpa only [children] using below)

private theorem rootSite_absent (id : LoanId) (start : Nat) (xs : List (Value A))
    (clean : ∀ value ∈ xs, hasId id value = false) : rootSite id start xs = none := by
  induction xs generalizing start with
  | nil => rfl
  | cons value rest ih =>
    simp [rootSite, site_absent id 64 value (clean value (by simp)),
      ih (start + 1) (fun v h => clean v (by simp [h]))]

private theorem frameSite_absent (id : LoanId) (xs : List (Value A))
    (clean : ∀ value ∈ xs, hasId id value = false) : frameSite id xs = none := by
  induction xs with
  | nil => rfl
  | cons value rest ih =>
    simp [frameSite, site_absent id 64 value (clean value (by simp)),
      ih (fun v h => clean v (by simp [h]))]

private theorem frameSite_append (id : LoanId) (first second : List (Value A)) :
    frameSite id (first ++ second) = (frameSite id first).or (frameSite id second) := by
  induction first with
  | nil => rfl
  | cons value rest ih =>
    cases result : site id 64 value <;> simp [frameSite, result, ih]

/-- Provenance follows the actual dummy-held chain, ending at the original resource root. -/
theorem current_lineage (offset : Nat) (i s value c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    lineage (current offset i s value c b frame) 16 (loan offset 6) =
        [loan offset 6, loan offset 5, loan offset 4, loan offset 3, loan offset 1] ∧
    anchor (loan offset 1) (current offset i s value c b frame) = some (.root 1, []) ∧
    target (current offset i s value c b frame) (.mutable (loan offset 6) (.atom value)) =
        some (.root 1) ∧
    anchor (loan offset 2) (current offset i s value c b frame) =
        some (.borrow (loan offset 0), [(retiringType, 2)]) := by
  have roots (index : Nat) (within : index < 7) (start : Nat) :
      rootSite (loan offset index) start frame.roots = none :=
    rootSite_absent _ _ _ (fun v h => allowed.clean index within v (by simp [values, h]))
  have locals (index : Nat) (within : index < 7) :
      frameSite (loan offset index) (frame.locals.map Prod.snd) = none :=
    frameSite_absent _ _ (fun v h => allowed.clean index within v
      (by simp only [values, List.mem_append]; aesop))
  have callers (index : Nat) (within : index < 7) :
      frameSite (loan offset index) (frame.callers.map (List.map Prod.snd)).flatten = none := by
    rw [← List.map_flatten]
    exact frameSite_absent _ _ (fun v h => allowed.clean index within v
      (by simp only [values, List.mem_append]; aesop))
  simp [current, retained, lineage, anchor, target, locate, extend, rootSite,
    frameValues, frameSite_append, frameSite, site, siteFields, anchorOf, loan_eq,
    roots 6 (by decide), roots 5 (by decide), roots 4 (by decide),
    roots 3 (by decide), roots 2 (by decide),
    locals 6 (by decide), locals 5 (by decide), locals 4 (by decide),
    locals 3 (by decide), locals 2 (by decide),
    callers 6 (by decide), callers 5 (by decide), callers 4 (by decide),
    callers 3 (by decide), callers 2 (by decide)]

/-- All four transitions are derived from the pre-entry frame and actual imported prefix. -/
theorem complete (offset : Nat) (i s before target c b : A) (frame : Context A)
    (allowed : FrameOK offset frame) :
    run LifecycleLoans.accessorCalls [.call 0 retiringDeclaration 1 3 []]
        (entry offset i s before c b frame) = some (current offset i s before c b frame) ∧
    LifecycleLoans.writeThrough 3 (.atom target) (current offset i s before c b frame) =
        some (current offset i s target c b frame) ∧
    endBorrow (loan offset 6) (current offset i s target c b frame) =
        some (childReleased offset i s target c b frame) ∧
    restore (parentContinuation offset) (childReleased offset i s target c b frame) =
        some (restored offset i s target c b frame) ∧
    endBorrow (loan offset 6) (restored offset i s target c b frame) = none :=
  ⟨entry_runs offset i s before c b frame allowed,
    write_current offset i s before target c b frame,
    release_current offset i s target c b frame allowed,
    restore_parents offset i s target c b frame allowed,
    restored_child_rejected offset i s target c b frame allowed⟩

end Minerva.Verification.Issy.LifecycleLoanFrames

/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.loan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.loan
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.FrameOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.FrameOK
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.entry
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.current' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.current
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.childReleased' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.childReleased
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.parentContinuation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.parentContinuation
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.restored' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.restored
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.entry_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.entry_runs
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.write_current' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.write_current
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.release_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.release_current
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.released_child_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.released_child_rejected
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.restore_parents' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.restore_parents
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.restored_child_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.restored_child_rejected
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.current_child' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.current_child
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.current_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.current_frame
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.childReleased_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.childReleased_frame
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.restored_frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.restored_frame
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.restored_roots' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.restored_roots
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.current_lineage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.current_lineage
/-- info: 'Minerva.Verification.Issy.LifecycleLoanFrames.complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleLoanFrames.complete
