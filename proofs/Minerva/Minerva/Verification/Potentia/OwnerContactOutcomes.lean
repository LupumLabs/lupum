import Minerva.Verification.Potentia.OwnerContact
/-! All-channel value reductions in the framed decoded observation. Native
execution, oracle fidelity and generic/borrow adequacy remain separate premises. -/
namespace Minerva.Verification.Potentia.OwnerContact
open Aeneas Aeneas.Std Aeneas.Std.Result _root_.Potentia.OwnerContact

variable {Ref : Type}

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
private theorem step_annotation (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id : Nat) (annotation : Annotation) (rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.annotation id annotation :: rest) store =
      runBlock fuel program oracle rest store := rfl
private theorem step_assign (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id slot : Nat) (t : Ty) (value : Expr t) (rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.assign id slot t value :: rest) store =
      match evalExpr store value with
      | none => Outcome.rejected
      | some value => runBlock fuel program oracle rest (put store slot t value) := rfl
private theorem step_call (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id slot : Nat) (t : Ty) (value : Call t) (unwind : List (Nat × Annotation))
    (rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.call id slot t value unwind :: rest) store =
      match args store value with
      | none => Outcome.rejected
      | some arguments =>
        (Outcome.returned () [⟨id, functionId value, arguments⟩]).bind fun _ =>
          (runCall fuel program oracle store value).bind fun result =>
            runBlock fuel program oracle rest (put store slot t result.2) := rfl
private theorem step_ret (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id : Nat) (rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.ret id :: rest) store =
      match _root_.Potentia.OwnerContact.get store (.result .map .mapError) 0 with
      | none => Outcome.rejected
      | some value => .returned (.done value) [] := rfl
private theorem call_ptr (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (first next : Expr .raw) :
    runCall (fuel+1) program oracle store (.ptrEq first next) =
      (match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.ptrEq f n)
      | _, _ => Outcome.rejected).bind fun value => .returned (.ptrEq first next, value) [] := rfl
private theorem call_checked (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (first next : Expr (.ref .map)) (same : Expr .bool) :
    runCall (fuel+1) program oracle store (.checked first next same) =
      (match args store (.checked first next same) with
      | none => Outcome.rejected
      | some arguments =>
        (runBlock fuel program oracle program.helper (entry arguments)).bind fun control =>
          match control with | .done value => .returned value [] | .next _ => .rejected).bind
            fun value => .returned (.checked first next same, value) [] := rfl
private theorem get_put_same (store : Store Ref) (slot : Nat) (t : Ty) (value : Denote Ref t) :
    _root_.Potentia.OwnerContact.get (put store slot t value) t slot = some value := by
  simp [_root_.Potentia.OwnerContact.get, put]
private theorem get_put_ne (store : Store Ref) (slot other : Nat) (t u : Ty)
    (value : Denote Ref u) (different : other ≠ slot) :
    _root_.Potentia.OwnerContact.get (put store slot u value) t other =
      _root_.Potentia.OwnerContact.get store t other := by
  simp [_root_.Potentia.OwnerContact.get, put, different]
private theorem entry_first (t : Ty) (value : Denote Ref t) (tail : List (Dynamic Ref)) :
    _root_.Potentia.OwnerContact.get (entry (⟨t, value⟩ :: tail)) t 1 = some value := by
  simp [_root_.Potentia.OwnerContact.get, entry]
private theorem entry_next (head : Dynamic Ref) (t : Ty) (value : Denote Ref t)
    (tail : List (Dynamic Ref)) :
    _root_.Potentia.OwnerContact.get (entry (head :: ⟨t, value⟩ :: tail)) t 2 = some value := by
  simp [_root_.Potentia.OwnerContact.get, entry]
private theorem entry_third (head next : Dynamic Ref) (t : Ty) (value : Denote Ref t)
    (tail : List (Dynamic Ref)) :
    _root_.Potentia.OwnerContact.get (entry (head :: next :: ⟨t, value⟩ :: tail)) t 3 = some value := by
  simp [_root_.Potentia.OwnerContact.get, entry]
private theorem step_empty (fuel : Nat) (program : Program) (oracle : Oracle Ref) (store : Store Ref) :
    runBlock (fuel+1) program oracle [] store = .returned (.next store) [] := rfl
private theorem step_if (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id : Nat) (value : Expr .bool) (yes no rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.ifBool id value yes no :: rest) store =
      match evalExpr store value with
      | none => .rejected
      | some b =>
        (runBlock fuel program oracle (match (show Bool from b) with | true => yes | false => no) store).bind fun control =>
          match control with
          | .done value => .returned (.done value) []
          | .next store => runBlock fuel program oracle rest store := rfl
private theorem step_match (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (id : Nat) (a e : Ty) (value : Expr (.result a e)) (yes no rest : List Stmt) (store : Store Ref) :
    runBlock (fuel+1) program oracle (.matchResult id a e value yes no :: rest) store =
      match evalExpr store value with
      | none => .rejected
      | some r =>
        (runBlock fuel program oracle (match r with | .Ok _ => yes | .Err _ => no) store).bind fun control =>
          match control with
          | .done value => .returned (.done value) []
          | .next store => runBlock fuel program oracle rest store := rfl
private theorem call_sub (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (first next : Expr (.ref .substitution)) :
    runCall (fuel+1) program oracle store (.subThen first next) =
      (match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.subThen f n)
      | _, _ => Outcome.rejected).bind fun value => .returned (.subThen first next, value) [] := rfl
private theorem call_vertices (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (first next : Expr (.ref .vertices)) :
    runCall (fuel+1) program oracle store (.composeVertices first next) =
      (match evalExpr store first, evalExpr store next with
      | some f, some n => lifted (oracle.composeVertices f n)
      | _, _ => Outcome.rejected).bind fun value => .returned (.composeVertices first next, value) [] := rfl
private theorem call_new (fuel : Nat) (program : Program) (oracle : Oracle Ref)
    (store : Store Ref) (source target : Expr (.ref .quiver)) (vertices : Expr .vertices)
    (substitution : Expr .substitution) :
    runCall (fuel+1) program oracle store (.new source target vertices substitution) =
      (match args store (.new source target vertices substitution) with
      | none => Outcome.rejected
      | some arguments =>
        (runBlock fuel program oracle program.constructor (entry arguments)).bind fun control =>
          match control with | .done value => .returned value [] | .next _ => .rejected).bind
            fun value => .returned (.new source target vertices substitution, value) [] := rfl
private def finish (c : Control Ref) : Outcome Ref (MapResult Ref) :=
  match c with | .done x => .returned x [] | .next _ => .rejected

/-- The helper refuses the guard first, then consumes the actual numeric rows. -/
def checkedValue (oracle : Oracle Ref) (first next : MapRecord Ref) (same : Bool) :
    Result (MapResult Ref) :=
  match same with
  | false => .ok (.Err (.Map .WrongQuiv))
  | true => do
    let composed ← oracle.subThen first.substitution next.substitution
    match composed with
    | .Err error => .ok (.Err (.ImagePath error.arrow error.source))
    | .Ok substitution =>
      let vertices ← oracle.composeVertices first.vertices next.vertices
      newValue oracle first.source next.target vertices substitution

/-- Comparison uses the decoded intermediate operands before invoking the helper. -/
def wrapperValue (oracle : Oracle Ref) (first next : MapRecord Ref) : Result (MapResult Ref) := do
  let same ← oracle.ptrEq first.target next.source
  checkedValue oracle first next same

private theorem erase_bind (value : Outcome Ref α) (next : α → Outcome Ref β) :
    (value.bind next).eraseEvents =
      value.eraseEvents.bind (fun a => (next a).eraseEvents) := by
  cases value with
  | returned a events => cases hn : next a <;> simp [Outcome.bind, Outcome.eraseEvents, hn]
  | failed error => rfl
  | diverged => rfl
  | rejected => rfl

private theorem bind_returned_nil (a : α) (next : α → Outcome Ref β) :
    (Outcome.returned a []).bind next = next a := by
  cases hn : next a <;> simp [Outcome.bind, hn]
private theorem bind_failed (e : Error) (next : α → Outcome Ref β) :
    (Outcome.failed e).bind next = .failed e := rfl
private theorem bind_diverged (next : α → Outcome Ref β) :
    (Outcome.diverged).bind next = .diverged := rfl
private theorem bind_rejected (next : α → Outcome Ref β) :
    (Outcome.rejected).bind next = .rejected := rfl
private theorem erase_returned (a : α) (events : List (Event Ref)) :
    (Outcome.returned a events).eraseEvents = .returned a [] := rfl
private theorem erase_failed (e : Error) :
    (Outcome.failed e : Outcome Ref α).eraseEvents = .failed e := rfl
private theorem erase_diverged :
    (Outcome.diverged : Outcome Ref α).eraseEvents = .diverged := rfl
private theorem erase_rejected :
    (Outcome.rejected : Outcome Ref α).eraseEvents = .rejected := rfl
private theorem erase_lifted (value : Result α) :
    (lifted value : Outcome Ref α).eraseEvents = lifted value := by
  cases value <;> rfl

private def doneValue (value : Result (MapResult Ref)) : Outcome Ref (Control Ref) :=
  (lifted value).bind (fun result => .returned (.done result) [])

private theorem constructor_block_value (oracle : Oracle Ref) (source target : Ref)
    (vertices : Vertices) (substitution : Substitution) (fuel : Nat) :
    (runBlock (fuel+128) production oracle constructorBody
      (entry (newArguments source target vertices substitution))).eraseEvents =
      doneValue (newValue oracle source target vertices substitution) := by
  have h := constructor_value oracle source target vertices substitution fuel
  change ((runBlock (fuel+128) production oracle constructorBody
      (entry (newArguments source target vertices substitution))).bind finish).eraseEvents =
      lifted (newValue oracle source target vertices substitution) at h
  cases hb : runBlock (fuel+128) production oracle constructorBody
      (entry (newArguments source target vertices substitution)) with
  | failed e =>
    cases hv : newValue oracle source target vertices substitution <;>
      simp [hb, hv, finish, lifted, Outcome.bind, Outcome.eraseEvents, doneValue] at h ⊢
    simp_all
  | diverged =>
    cases hv : newValue oracle source target vertices substitution <;>
      simp [hb, hv, finish, lifted, Outcome.bind, Outcome.eraseEvents, doneValue] at h ⊢
  | rejected =>
    cases hv : newValue oracle source target vertices substitution <;>
      simp [hb, hv, finish, lifted, Outcome.bind, Outcome.eraseEvents, doneValue] at h ⊢
  | returned control events =>
    cases control <;> cases hv : newValue oracle source target vertices substitution <;>
      simp [hb, hv, finish, lifted, Outcome.bind, Outcome.eraseEvents, doneValue] at h ⊢
    simp_all

private theorem helper_block_value (oracle : Oracle Ref) (first next : MapRecord Ref)
    (same : Bool) (fuel : Nat) :
    (runBlock (fuel+512) production oracle helperBody
      (entry (checkedArguments first next same))).eraseEvents =
      doneValue (checkedValue oracle first next same) := by
  cases same with
  | false => rfl
  | true =>
    cases hs : oracle.subThen first.substitution next.substitution with
    | fail e =>
      simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
        step_empty, step_if, step_match, call_sub, call_vertices, call_new,
        get_put_same, get_put_ne, entry_first, entry_next, entry_third,
        checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
        erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs]
    | div =>
      simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
        step_empty, step_if, step_match, call_sub, call_vertices, call_new,
        get_put_same, get_put_ne, entry_first, entry_next, entry_third,
        checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
        erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs]
    | ok composed =>
      cases composed with
      | Err e =>
        simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
          step_empty, step_if, step_match, call_sub, call_vertices, call_new,
          get_put_same, get_put_ne, entry_first, entry_next, entry_third,
          checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
          erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs]
        rfl
      | Ok substitution =>
        cases hv : oracle.composeVertices first.vertices next.vertices with
        | fail e =>
          simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
            step_empty, step_if, step_match, call_sub, call_vertices, call_new,
            get_put_same, get_put_ne, entry_first, entry_next, entry_third,
            checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
            erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs, hv]
        | div =>
          simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
            step_empty, step_if, step_match, call_sub, call_vertices, call_new,
            get_put_same, get_put_ne, entry_first, entry_next, entry_third,
            checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
            erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs, hv]
        | ok vertices =>
          have hc := constructor_block_value oracle first.source next.target vertices substitution (fuel+335)
          dsimp [production, helperBody, newArguments] at hc
          simp [production, helperBody, step_annotation, step_assign, step_call, step_ret,
            step_empty, step_if, step_match, call_sub, call_vertices, call_new,
            get_put_same, get_put_ne, entry_first, entry_next, entry_third,
            checkedArguments, wrapperArguments, args, evalExpr, Option.map, Option.bind,
            erase_bind, bind_returned_nil, bind_failed, bind_diverged, bind_rejected,
        erase_returned, erase_failed, erase_diverged, erase_rejected, erase_lifted,
        lifted, checkedValue, doneValue, hs, hv, hc]
          cases hn : newValue oracle first.source next.target vertices substitution <;>
            simp [hn, Outcome.bind, Outcome.eraseEvents]

private theorem wrapper_factor (oracle : Oracle Ref) (first next : MapRecord Ref)
    (body : List Stmt) (fuel : Nat) :
    (execute (fuel + 527) { production with helper := body } oracle 9
      (wrapperArguments first next)).eraseEvents =
      ((lifted (oracle.ptrEq first.target next.source)).bind fun same =>
        (runBlock (fuel + 512) { production with helper := body } oracle body
          (entry (checkedArguments first next same))).bind finish).eraseEvents := by
  cases hp : oracle.ptrEq first.target next.source with
  | fail error =>
    simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
      step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
      entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
      Option.map, Option.bind, wrapperArguments, hp]
  | div =>
    simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
      step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
      entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
      Option.map, Option.bind, wrapperArguments, hp]
  | ok same =>
    cases hr : runBlock (fuel + 512) { production with helper := body } oracle body
        (entry (checkedArguments first next same)) with
    | failed e =>
      dsimp [production, wrapperBody, checkedArguments, wrapperArguments] at hr
      simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
        step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
        entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
        Option.map, Option.bind, checkedArguments, wrapperArguments, hp, hr]
    | diverged =>
      dsimp [production, wrapperBody, checkedArguments, wrapperArguments] at hr
      simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
        step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
        entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
        Option.map, Option.bind, checkedArguments, wrapperArguments, hp, hr]
    | rejected =>
      dsimp [production, wrapperBody, checkedArguments, wrapperArguments] at hr
      simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
        step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
        entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
        Option.map, Option.bind, checkedArguments, wrapperArguments, hp, hr]
    | returned control events =>
      cases control <;>
      dsimp [production, wrapperBody, checkedArguments, wrapperArguments] at hr <;>
      simp [execute, production, wrapperBody, step_annotation, step_assign, step_call,
        step_ret, call_ptr, call_checked, get_put_same, get_put_ne, args, evalExpr,
        entry_first, entry_next, Outcome.bind, Outcome.eraseEvents, lifted,
        Option.map, Option.bind, checkedArguments, wrapperArguments, hp, hr, finish]

/-- The decoded helper preserves every value channel at sufficient observation fuel. -/
theorem checked_value (oracle : Oracle Ref) (first next : MapRecord Ref) (same : Bool) (fuel : Nat) :
    (execute (fuel+512) production oracle 30 (checkedArguments first next same)).eraseEvents =
      lifted (checkedValue oracle first next same) := by
  change ((runBlock (fuel+512) production oracle helperBody
    (entry (checkedArguments first next same))).bind finish).eraseEvents = _
  rw [erase_bind, helper_block_value]
  cases hv : checkedValue oracle first next same <;>
    simp [doneValue, lifted, finish, Outcome.bind, Outcome.eraseEvents, hv]

/-- The decoded wrapper uses the actual intermediate roots and forwards every value channel. -/
theorem wrapper_value (oracle : Oracle Ref) (first next : MapRecord Ref) (fuel : Nat) :
    (execute (fuel+527) production oracle 9 (wrapperArguments first next)).eraseEvents =
      lifted (wrapperValue oracle first next) := by
  have hf := wrapper_factor oracle first next helperBody fuel
  change (execute (fuel+527) production oracle 9 (wrapperArguments first next)).eraseEvents =
    ((lifted (oracle.ptrEq first.target next.source)).bind fun same =>
      (runBlock (fuel+512) production oracle helperBody
        (entry (checkedArguments first next same))).bind finish).eraseEvents at hf
  rw [hf, erase_bind]
  simp only [erase_lifted, erase_bind, helper_block_value]
  cases hp : oracle.ptrEq first.target next.source with
  | fail e => simp [hp, wrapperValue, lifted, Outcome.bind]
  | div => simp [hp, wrapperValue, lifted, Outcome.bind]
  | ok same =>
    cases hv : checkedValue oracle first next same <;>
      simp [hp, hv, wrapperValue, lifted, doneValue, finish, Outcome.bind, Outcome.eraseEvents]


private theorem lifted_returned_iff (value : Result α) (output : α) :
    (lifted value : Outcome Ref α) = .returned output [] ↔ value = .ok output := by
  cases value <;> simp [lifted]

private theorem new_value_success (oracle : Oracle Ref) (source target : Ref)
    (vertices : Vertices) (substitution : Substitution) (output : MapRecord Ref)
    (returned : newValue oracle source target vertices substitution = .ok (.Ok output)) :
    oracle.validateVertices vertices = .ok (.Ok ()) ∧
    oracle.validateImages source target vertices substitution = .ok (.Ok ()) ∧
    output = ⟨source, target, vertices, substitution⟩ := by
  cases hv : oracle.validateVertices vertices with
  | fail e => simp [newValue, hv] at returned
  | div => simp [newValue, hv] at returned
  | ok checked =>
    cases checked with
    | Err e => simp [newValue, hv] at returned
    | Ok val =>
      cases val
      cases hi : oracle.validateImages source target vertices substitution with
      | fail e => simp [newValue, hv, hi] at returned
      | div => simp [newValue, hv, hi] at returned
      | ok checked =>
        cases checked with
        | Err e => simp [newValue, hv, hi] at returned
        | Ok val =>
          cases val
          refine ⟨rfl, rfl, ?_⟩
          simpa [newValue, hv, hi] using returned.symm

private theorem checked_value_success (oracle : Oracle Ref) (first next : MapRecord Ref)
    (same : Bool) (output : MapRecord Ref)
    (returned : checkedValue oracle first next same = .ok (.Ok output)) :
    same = true ∧ ∃ substitution vertices,
      oracle.subThen first.substitution next.substitution = .ok (.Ok substitution) ∧
      oracle.composeVertices first.vertices next.vertices = .ok vertices ∧
      oracle.validateVertices vertices = .ok (.Ok ()) ∧
      oracle.validateImages first.source next.target vertices substitution = .ok (.Ok ()) ∧
      output = ⟨first.source, next.target, vertices, substitution⟩ := by
  cases same with
  | false => simp [checkedValue] at returned
  | true =>
    cases hs : oracle.subThen first.substitution next.substitution with
    | fail e => simp [checkedValue, hs] at returned
    | div => simp [checkedValue, hs] at returned
    | ok composed =>
      cases composed with
      | Err e => simp [checkedValue, hs] at returned
      | Ok substitution =>
        cases hv : oracle.composeVertices first.vertices next.vertices with
        | fail e => simp [checkedValue, hs, hv] at returned
        | div => simp [checkedValue, hs, hv] at returned
        | ok vertices =>
          have hn : newValue oracle first.source next.target vertices substitution = .ok (.Ok output) := by
            simpa [checkedValue, hs, hv] using returned
          exact ⟨rfl, substitution, vertices, rfl, rfl,
            new_value_success oracle first.source next.target vertices substitution output hn⟩

/-- An actual successful helper run determines the numeric rows and every returned field. -/
theorem checked_success_fields (oracle : Oracle Ref) (first next : MapRecord Ref)
    (same : Bool) (fuel : Nat) (output : MapRecord Ref) (events : List (Event Ref))
    (returned : Exec (fuel+512) production oracle 30 (checkedArguments first next same)
      (.returned (.Ok output) events)) :
    same = true ∧ ∃ substitution vertices,
      oracle.subThen first.substitution next.substitution = .ok (.Ok substitution) ∧
      oracle.composeVertices first.vertices next.vertices = .ok vertices ∧
      oracle.validateVertices vertices = .ok (.Ok ()) ∧
      oracle.validateImages first.source next.target vertices substitution = .ok (.Ok ()) ∧
      output = ⟨first.source, next.target, vertices, substitution⟩ := by
  have seen := congrArg Outcome.eraseEvents returned
  rw [checked_value oracle first next same fuel] at seen
  have value := (lifted_returned_iff (Ref := Ref) (checkedValue oracle first next same) (.Ok output)).mp
    (by simpa only [Outcome.eraseEvents] using seen)
  exact checked_value_success oracle first next same output value

/-- A successful wrapper run additionally determines the actual comparison row. -/
theorem wrapper_success_fields (oracle : Oracle Ref) (first next : MapRecord Ref)
    (fuel : Nat) (output : MapRecord Ref) (events : List (Event Ref))
    (returned : Exec (fuel+527) production oracle 9 (wrapperArguments first next)
      (.returned (.Ok output) events)) :
    oracle.ptrEq first.target next.source = .ok true ∧ ∃ substitution vertices,
      oracle.subThen first.substitution next.substitution = .ok (.Ok substitution) ∧
      oracle.composeVertices first.vertices next.vertices = .ok vertices ∧
      oracle.validateVertices vertices = .ok (.Ok ()) ∧
      oracle.validateImages first.source next.target vertices substitution = .ok (.Ok ()) ∧
      output = ⟨first.source, next.target, vertices, substitution⟩ := by
  have seen := congrArg Outcome.eraseEvents returned
  rw [wrapper_value oracle first next fuel] at seen
  have value := (lifted_returned_iff (Ref := Ref) (wrapperValue oracle first next) (.Ok output)).mp
    (by simpa only [Outcome.eraseEvents] using seen)
  cases hp : oracle.ptrEq first.target next.source with
  | fail e => simp [wrapperValue, hp] at value
  | div => simp [wrapperValue, hp] at value
  | ok same =>
    have hv : checkedValue oracle first next same = .ok (.Ok output) := by
      simpa [wrapperValue, hp] using value
    have hc := checked_value_success oracle first next same output hv
    exact ⟨hc.1 ▸ rfl, hc.2⟩

/-- A false helper flag precedes every numeric row, without a numeric success premise. -/
theorem checked_wrong_quiv (oracle : Oracle Ref) (first next : MapRecord Ref) (fuel : Nat) :
    (execute (fuel+512) production oracle 30 (checkedArguments first next false)).eraseEvents =
      .returned (.Err (.Map .WrongQuiv)) [] := by
  rw [checked_value]
  rfl

/-- A substitution refusal preserves both its arrow index and complete path error. -/
theorem checked_image_error (oracle : Oracle Ref) (first next : MapRecord Ref) (fuel : Nat)
    (error : potentia.word_substitution.ImageError)
    (refused : oracle.subThen first.substitution next.substitution = .ok (.Err error)) :
    (execute (fuel+512) production oracle 30 (checkedArguments first next true)).eraseEvents =
      .returned (.Err (.ImagePath error.arrow error.source)) [] := by
  rw [checked_value]
  simp [checkedValue, refused, lifted]

end Minerva.Verification.Potentia.OwnerContact

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checkedValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checkedValue

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapperValue' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapperValue

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checked_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checked_value

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapper_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapper_value

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checked_success_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checked_success_fields

/-- info: 'Minerva.Verification.Potentia.OwnerContact.wrapper_success_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.wrapper_success_fields

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checked_wrong_quiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checked_wrong_quiv

/-- info: 'Minerva.Verification.Potentia.OwnerContact.checked_image_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.OwnerContact.checked_image_error
