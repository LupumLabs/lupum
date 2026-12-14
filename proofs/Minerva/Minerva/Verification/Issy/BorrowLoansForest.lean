import Minerva.Verification.Issy.BorrowLoansStep
import Minerva.Verification.Issy.LifecycleLoans

/-! Restoration of a reborrow forest.

This module states the D8 restoration law intake for `restore`. A forest
certificate names the selected loan identities, child first, and for each one the borrow whose
content holds its loan; `none` puts the loan on the surviving boundary. `ForestCert.check`
decides on the full context (locals, caller frames, dummies, roots): each selected borrow is the
only one of its identity and is exposed (no borrow content holds it); each selected loan is the
only one of its identity; each payload holds the loans of exactly its children and no selected
borrow; the payloads rebuilt in the listed order pass the interpreter's clean check and hold no
selected borrow; and every child precedes its parent in the list.

`fill` describes the context after a set of selected borrows has ended: an ended borrow is
`bottom`, and the loan of an ended borrow holds its rebuilt payload. Under a passing check, one
`endBorrow` step moves the context from one such state to the next when every child of the ended
borrow has ended (`endBorrow_fill`). So every child-first schedule restores to one context,
`ForestCert.rebuild` (`restore_eq_rebuild_of_check`), and a schedule that ends a parent before
one of its children is refused with `none` (`restore_eq_none_of_parentFirst`). The depth premise
`ForestCert.Shallow` bounds only the contexts before each step.

The certificate is sufficient, not complete. The check reads no atom (`check_mapAtoms`). On
the landed client `called` it passes (`called_check`: the client with erased atoms passes by
`decide +kernel`) with the restoration parents 6, 5, 4, 3, 2, 0. Loan 3 restores into borrow 2,
while `lineage` follows the empty-path link to borrow 1 (`called_parent_not_lineage`). `lineage`
stays a derived notion. The lens laws are per-step lemmas: PutGet for a clean write
(`endBorrow_putGet`), GetPut for a clean view (`borrow_endBorrow_getPut`), and the one-shot law
`endBorrow_consumed` of `BorrowLoansStep`. `borrow` admits a view with a nested loan or shared
loan, and an immediate close of that view is refused (`nested_view_refused`).

Placement. This module extends the Issy loan lane and adds no new family. It imports
`BorrowLoansStep` and `LifecycleLoans`, and it is outside the `lifecycle-origins.py` replay.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

/-! ## Restoration as a fold -/

/-- `restore` is the monadic fold of `endBorrow` over the schedule. -/
theorem restore_eq_foldlM (ids : List LoanId) (context : Context A) :
    restore ids context = ids.foldlM (fun current id => endBorrow id current) context := by
  induction ids generalizing context with
  | nil => rfl
  | cons id rest ih =>
      simp only [restore, List.foldlM_cons, Option.bind_eq_bind]
      cases endBorrow id context with
      | none => rfl
      | some next => exact ih next

/-- A schedule restores in two parts. -/
theorem restore_append (first second : List LoanId) (context : Context A) :
    restore (first ++ second) context = (restore first context).bind (restore second) := by
  induction first generalizing context with
  | nil => rfl
  | cons id rest ih =>
      simp only [List.cons_append, restore, Option.bind_eq_bind]
      cases endBorrow id context with
      | none => rfl
      | some next => exact ih next

/-! ## Filled values -/

mutual
/-- The value after the borrows in `ended` have ended: an ended borrow is `bottom`, and a loan
with a table entry holds that entry. Shared payloads are not entered. -/
def fill (ended : LoanId → Bool) (table : LoanId → Option (Value A)) : Value A → Value A
  | .mutable id child => if ended id then .bottom else .mutable id (fill ended table child)
  | .loan id => match table id with
    | some value => value
    | none => .loan id
  | .record declaration fields => .record declaration (fillList ended table fields)
  | .bottom => .bottom
  | .atom value => .atom value
  | .reserved id => .reserved id
  | .shared id payload => .shared id payload

/-- `fill` on each value of a list. -/
def fillList (ended : LoanId → Bool) (table : LoanId → Option (Value A)) :
    List (Value A) → List (Value A)
  | [] => []
  | value :: rest => fill ended table value :: fillList ended table rest
end

private theorem fillList_eq_map (ended : LoanId → Bool) (table : LoanId → Option (Value A)) :
    ∀ values : List (Value A), fillList ended table values = values.map (fill ended table)
  | [] => rfl
  | value :: rest => by
      simp only [fillList, List.map_cons, fillList_eq_map ended table rest]

/-- `fill` on the values of a local frame. -/
def fillLocals (ended : LoanId → Bool) (table : LoanId → Option (Value A)) (locals : Locals A) :
    Locals A :=
  locals.map fun entry => (entry.1, fill ended table entry.2)

/-- `fill` on every value of a context. The frame layout is unchanged. -/
def fillContext (ended : LoanId → Bool) (table : LoanId → Option (Value A)) (context : Context A) :
    Context A :=
  { context with
    locals := fillLocals ended table context.locals
    callers := context.callers.map (fillLocals ended table)
    dummies := context.dummies.map (fill ended table)
    roots := context.roots.map (fill ended table) }

private theorem values_fillContext (ended : LoanId → Bool) (table : LoanId → Option (Value A))
    (context : Context A) :
    values (fillContext ended table context) = (values context).map (fill ended table) := by
  simp [values, fillContext, fillLocals, List.map_flatten, Function.comp_def]

private theorem shape_fillContext (ended : LoanId → Bool) (table : LoanId → Option (Value A))
    (context : Context A) : shape (fillContext ended table context) = shape context := by
  simp [shape, fillContext, fillLocals, Function.comp_def]

/-! ## Scan counts -/

mutual
private theorem hits_false_le_true (test : Value A → Bool) :
    ∀ value : Value A, hits false test value ≤ hits true test value
  | .record declaration fields => by
      have below := hitsList_false_le_true test fields
      simp only [hits]
      split <;> omega
  | .mutable id child => by
      simp only [hits]
      split <;> simp
  | .bottom | .atom _ | .reserved _ | .loan _ | .shared _ _ => by simp [hits]

private theorem hitsList_false_le_true (test : Value A → Bool) :
    ∀ values : List (Value A), hitsList false test values ≤ hitsList true test values
  | [] => le_refl _
  | value :: rest => by
      have head := hits_false_le_true test value
      have tail := hitsList_false_le_true test rest
      simp only [hitsList]
      omega
end

/-- Equal scan counts over a list are equal at each member. -/
private theorem hits_eq_of_hitsList_eq (test : Value A → Bool) :
    ∀ values : List (Value A), hitsList true test values = hitsList false test values →
      ∀ value ∈ values, hits true test value = hits false test value
  | [], _, _, member => absurd member (List.not_mem_nil)
  | head :: rest, same, value, member => by
      have first := hits_false_le_true test head
      have second := hitsList_false_le_true test rest
      simp only [hitsList] at same
      rcases List.mem_cons.mp member with rfl | member
      · omega
      · exact hits_eq_of_hitsList_eq test rest (by omega) value member

private theorem depth_le_depthList' :
    ∀ {values : List (Value A)} {value : Value A}, value ∈ values → depth value ≤ depthList values
  | _ :: rest, value, .head _ => by simp only [depthList]; omega
  | head :: rest, value, .tail _ member => by
      have below := depth_le_depthList' member
      simp only [depthList]
      omega

/-! ## Payloads -/

mutual
/-- The contents of the borrows `id` that the first scan of `endBorrow` reaches. Borrow contents
and shared payloads are not entered. -/
def payloads (id : LoanId) : Value A → List (Value A)
  | .mutable found child => if found = id then [child] else []
  | .record _ fields => payloadsList id fields
  | _ => []

/-- `payloads` over a list of values. -/
def payloadsList (id : LoanId) : List (Value A) → List (Value A)
  | [] => []
  | value :: rest => payloads id value ++ payloadsList id rest
end

mutual
private theorem payloads_length (id : LoanId) :
    ∀ value : Value A, (payloads id value).length = hits false (isBorrow id) value
  | .record declaration fields => by
      simp only [payloads, hits, isBorrow, Bool.false_eq_true, ↓reduceIte]
      exact payloadsList_length id fields
  | .mutable found child => by
      by_cases same : found = id <;> simp [payloads, hits, isBorrow, same]
  | .bottom | .atom _ | .reserved _ | .loan _ | .shared _ _ => by simp [payloads, hits, isBorrow]

private theorem payloadsList_length (id : LoanId) :
    ∀ values : List (Value A), (payloadsList id values).length = hitsList false (isBorrow id) values
  | [] => rfl
  | value :: rest => by
      simp only [payloadsList, hitsList, List.length_append, payloads_length id value,
        payloadsList_length id rest]
end

private theorem payloadsList_append (id : LoanId) :
    ∀ first second : List (Value A),
      payloadsList id (first ++ second) = payloadsList id first ++ payloadsList id second
  | [], _ => rfl
  | value :: rest, second => by
      simp only [List.cons_append, payloadsList, payloadsList_append id rest second,
        List.append_assoc]

/-! ## Filling laws -/

mutual
/-- `fill` reads only the identities that the entering scans see. -/
theorem fill_congr {first second : LoanId → Bool} {table table' : LoanId → Option (Value A)} :
    ∀ value : Value A,
      (∀ id, hits true (isBorrow id) value ≠ 0 → first id = second id) →
      (∀ id, hits true (isLoan id) value ≠ 0 → table id = table' id) →
      fill first table value = fill second table' value
  | .mutable found child, ended, loans => by
      have here : first found = second found := ended found (by simp [hits, isBorrow])
      have inner := fill_congr child
        (fun id seen => by
          by_cases same : found = id
          · exact same ▸ here
          · exact ended id (by simpa [hits, isBorrow, same] using seen))
        (fun id seen => loans id (by simpa [hits, isLoan] using seen))
      simp only [fill, here, inner]
  | .loan found, _, loans => by
      have here := loans found (by simp [hits, isLoan])
      simp only [fill, here]
  | .record declaration fields, ended, loans => by
      have inner := fillList_congr fields
        (fun id seen => ended id (by simpa [hits, isBorrow] using seen))
        (fun id seen => loans id (by simpa [hits, isLoan] using seen))
      simp only [fill, inner]
  | .bottom, _, _ | .atom _, _, _ | .reserved _, _, _ | .shared _ _, _, _ => rfl

private theorem fillList_congr {first second : LoanId → Bool} {table table' : LoanId → Option (Value A)} :
    ∀ values : List (Value A),
      (∀ id, hitsList true (isBorrow id) values ≠ 0 → first id = second id) →
      (∀ id, hitsList true (isLoan id) values ≠ 0 → table id = table' id) →
      fillList first table values = fillList second table' values
  | [], _, _ => rfl
  | value :: rest, ended, loans => by
      have head := fill_congr value
        (fun id seen => ended id (by simp only [hitsList]; omega))
        (fun id seen => loans id (by simp only [hitsList]; omega))
      have tail := fillList_congr rest
        (fun id seen => ended id (by simp only [hitsList]; omega))
        (fun id seen => loans id (by simp only [hitsList]; omega))
      simp only [fillList, head, tail]
end

/-- With nothing ended and no table entry, `fill` is the identity. -/
private theorem fill_none : ∀ value : Value A, fill (fun _ => false) (fun _ => none) value = value
  | .mutable id child => by simp only [fill, fill_none child, Bool.false_eq_true, ↓reduceIte]
  | .loan _ => rfl
  | .record declaration fields => by
      simp only [fill, fillList_eq_map]
      congr 1
      conv_rhs => rw [← List.map_id fields]
      exact List.map_congr_left fun value _ => fill_none value
  | .bottom | .atom _ | .reserved _ | .shared _ _ => rfl

private theorem fillContext_none (context : Context A) :
    fillContext (fun _ => false) (fun _ => none) context = context := by
  apply context_ext (shape_fillContext _ _ _)
  rw [values_fillContext]
  conv_rhs => rw [← List.map_id (values context)]
  exact List.map_congr_left fun value _ => fill_none value

mutual
/-- Ending more borrows does not increase depth. -/
private theorem depth_fill_mono {first second : LoanId → Bool} {table : LoanId → Option (Value A)}
    (more : ∀ id, first id = true → second id = true) :
    ∀ value : Value A, depth (fill second table value) ≤ depth (fill first table value)
  | .mutable id child => by
      have inner := depth_fill_mono (table := table) more child
      by_cases ended : first id = true
      · simp [fill, ended, more id ended, depth]
      · by_cases ended' : second id = true
        · simp [fill, ended', depth]
        · simp only [Bool.not_eq_true] at ended ended'
          simp only [fill, ended, ended', Bool.false_eq_true, ↓reduceIte, depth]
          omega
  | .record declaration fields => by
      have inner := depthList_fill_mono (table := table) more fields
      simp only [fill, depth]
      omega
  | .loan _ | .bottom | .atom _ | .reserved _ | .shared _ _ => le_refl _

private theorem depthList_fill_mono {first second : LoanId → Bool} {table : LoanId → Option (Value A)}
    (more : ∀ id, first id = true → second id = true) :
    ∀ values : List (Value A),
      depthList (fillList second table values) ≤ depthList (fillList first table values)
  | [] => le_refl _
  | value :: rest => by
      have head := depth_fill_mono (table := table) more value
      have tail := depthList_fill_mono (table := table) more rest
      simp only [fillList, depthList]
      omega
end

/-! ## One step on filled values -/

/-- The borrow `ℓ` ends besides the borrows in `ended`. -/
def endOne (ended : LoanId → Bool) (ℓ : LoanId) : LoanId → Bool :=
  fun id => decide (id = ℓ) || ended id

/-- The loan `ℓ` receives `value` besides the entries of `table`. -/
def putOne (table : LoanId → Option (Value A)) (ℓ : LoanId) (value : Value A) :
    LoanId → Option (Value A) :=
  fun id => if id = ℓ then some value else table id

private theorem payloadsList_map (id : LoanId) (g : Value A → Value A) :
    ∀ values : List (Value A),
      (payloadsList id values).map g = (values.map fun value => (payloads id value).map g).flatten
  | [] => rfl
  | value :: rest => by
      simp only [payloadsList, List.map_append, List.map_cons, List.flatten_cons,
        payloadsList_map id g rest]

private theorem split_exposed {test : Value A → Bool} {value : Value A} {rest : List (Value A)}
    (same : hitsList true test (value :: rest) = hitsList false test (value :: rest)) :
    hits true test value = hits false test value ∧
      hitsList true test rest = hitsList false test rest := by
  have first := hits_false_le_true test value
  have second := hitsList_false_le_true test rest
  simp only [hitsList] at same
  omega

mutual
/-- The first scan of `endBorrow ℓ` on a filled value: it ends the exposed borrows `ℓ` of the
value and finds their filled contents. -/
theorem rewrite_fill_borrow {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (live : ended ℓ = false)
    (filled : ∀ id value, table id = some value → hits false (isBorrow ℓ) value = 0) :
    ∀ (value : Value A) (fuel : Nat),
      hits true (isBorrow ℓ) value = hits false (isBorrow ℓ) value →
      depth (fill ended table value) < fuel →
      rewrite false (borrowEdit ℓ) fuel (fill ended table value) =
        some (fill (endOne ended ℓ) table value, (payloads ℓ value).map (fill ended table))
  | _, 0, _, shallow => absurd shallow (Nat.not_lt_zero _)
  | .mutable found child, fuel + 1, exposed, _ => by
      by_cases same : found = ℓ
      · subst same
        simp [fill, live, rewrite, borrowEdit, endOne, payloads]
      · by_cases endedFound : ended found = true
        · simp [fill, endedFound, rewrite, borrowEdit, endOne, payloads, same]
        · have hidden : hits true (isBorrow ℓ) child = 0 := by
            simpa [hits, isBorrow, same] using exposed
          have inner : fill (endOne ended ℓ) table child = fill ended table child :=
            fill_congr child
              (fun id seen => by
                by_cases atLoan : id = ℓ
                · subst atLoan
                  exact absurd hidden seen
                · simp [endOne, atLoan])
              (fun _ _ => rfl)
          simp only [Bool.not_eq_true] at endedFound
          simp [fill, endedFound, rewrite, borrowEdit, endOne, payloads, same, inner]
  | .loan found, fuel + 1, _, shallow => by
      cases entry : table found with
      | none => simp [fill, entry, rewrite, borrowEdit, payloads]
      | some value =>
          have unchanged := rewrite_of_hits_zero (borrowEdit_isSome ℓ) (fuel + 1) value
            (filled found value entry) (by simpa [fill, entry] using shallow)
          simp only [fill, entry, payloads, List.map_nil]
          exact unchanged
  | .record declaration fields, fuel + 1, exposed, shallow => by
      have exposedFields : hitsList true (isBorrow ℓ) fields = hitsList false (isBorrow ℓ) fields := by
        simpa [hits, isBorrow] using exposed
      have shallowFields : ∀ value ∈ fields, depth (fill ended table value) < fuel := by
        intro value member
        have below := depth_le_depthList' (List.mem_map_of_mem (f := fill ended table) member)
        simp only [fill, depth, fillList_eq_map] at shallow
        omega
      have mapped := rewriteList_fill_borrow live filled fields fuel exposedFields shallowFields
      simp only [fill, rewrite, borrowEdit, Option.bind_eq_bind]
      rw [mapped]
      simp only [Option.bind_some, Option.pure_def, List.map_map, Function.comp_def,
        fillList_eq_map, payloads, payloadsList_map]
  | .bottom, fuel + 1, _, _ => by simp [fill, rewrite, borrowEdit, payloads]
  | .atom _, fuel + 1, _, _ => by simp [fill, rewrite, borrowEdit, payloads]
  | .reserved _, fuel + 1, _, _ => by simp [fill, rewrite, borrowEdit, payloads]
  | .shared _ _, fuel + 1, _, _ => by simp [fill, rewrite, borrowEdit, payloads]

private theorem rewriteList_fill_borrow {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (live : ended ℓ = false)
    (filled : ∀ id value, table id = some value → hits false (isBorrow ℓ) value = 0) :
    ∀ (values : List (Value A)) (fuel : Nat),
      hitsList true (isBorrow ℓ) values = hitsList false (isBorrow ℓ) values →
      (∀ value ∈ values, depth (fill ended table value) < fuel) →
      (fillList ended table values).mapM (rewrite false (borrowEdit ℓ) fuel) =
        some (values.map fun value =>
          (fill (endOne ended ℓ) table value, (payloads ℓ value).map (fill ended table)))
  | [], _, _, _ => rfl
  | value :: rest, fuel, exposed, shallow => by
      obtain ⟨head, tail⟩ := split_exposed exposed
      simp only [fillList, List.mapM_cons,
        rewrite_fill_borrow live filled value fuel head (shallow value List.mem_cons_self),
        rewriteList_fill_borrow live filled rest fuel tail
          (fun other member => shallow other (List.mem_cons_of_mem _ member))]
      rfl
end

mutual
/-- The second scan of `endBorrow ℓ` on a filled value: each scanned loan `ℓ` receives the
restored value. -/
theorem rewrite_fill_loan {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (restored : Value A) (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isLoan ℓ) value = 0) :
    ∀ (value : Value A) (fuel : Nat), depth (fill ended table value) < fuel →
      ∃ found, rewrite true (loanEdit ℓ restored) fuel (fill ended table value) =
          some (fill ended (putOne table ℓ restored) value, found) ∧
        found.length = hits true (isLoan ℓ) (fill ended table value)
  | _, 0, shallow => absurd shallow (Nat.not_lt_zero _)
  | .mutable found child, fuel + 1, shallow => by
      by_cases endedFound : ended found = true
      · exact ⟨[], by simp [fill, endedFound, rewrite, loanEdit], by simp [fill, endedFound, hits, isLoan]⟩
      · simp only [Bool.not_eq_true] at endedFound
        have below : depth (fill ended table child) < fuel := by
          simp only [fill, endedFound, Bool.false_eq_true, ↓reduceIte, depth] at shallow
          omega
        obtain ⟨found', inner, length⟩ := rewrite_fill_loan restored unfilled filled child fuel below
        refine ⟨found', ?_, ?_⟩
        · simp [fill, endedFound, rewrite, loanEdit, inner]
        · simpa [fill, endedFound, hits, isLoan] using length
  | .loan found, fuel + 1, shallow => by
      cases entry : table found with
      | none =>
          by_cases same : found = ℓ
          · subst same
            exact ⟨[.loan found], by simp [fill, entry, rewrite, loanEdit, putOne],
              by simp [fill, entry, hits, isLoan]⟩
          · exact ⟨[], by simp [fill, entry, rewrite, loanEdit, putOne, same],
              by simp [fill, entry, hits, isLoan, same]⟩
      | some value =>
          have other : found ≠ ℓ := fun same => by rw [same, unfilled] at entry; cases entry
          have unchanged := rewrite_of_hits_zero (loanEdit_isSome ℓ restored) (fuel + 1) value
            (filled found value entry) (by simpa [fill, entry] using shallow)
          refine ⟨[], ?_, ?_⟩
          · simp only [fill, entry, putOne, other, ↓reduceIte]
            exact unchanged
          · simp [fill, entry, filled found value entry]
  | .record declaration fields, fuel + 1, shallow => by
      have shallowFields : ∀ value ∈ fields, depth (fill ended table value) < fuel := by
        intro value member
        have below := depth_le_depthList' (List.mem_map_of_mem (f := fill ended table) member)
        simp only [fill, depth, fillList_eq_map] at shallow
        omega
      obtain ⟨results, mapped, firsts, length⟩ :=
        rewriteList_fill_loan restored unfilled filled fields fuel shallowFields
      refine ⟨(results.map Prod.snd).flatten, ?_, ?_⟩
      · simp only [fill, rewrite, loanEdit, Option.bind_eq_bind]
        rw [mapped]
        simp only [Option.bind_some, Option.pure_def, firsts]
      · simpa [fill, hits, isLoan] using length
  | .bottom, fuel + 1, _ => ⟨[], by simp [fill, rewrite, loanEdit], by simp [fill, hits, isLoan]⟩
  | .atom _, fuel + 1, _ => ⟨[], by simp [fill, rewrite, loanEdit], by simp [fill, hits, isLoan]⟩
  | .reserved _, fuel + 1, _ =>
      ⟨[], by simp [fill, rewrite, loanEdit], by simp [fill, hits, isLoan]⟩
  | .shared _ _, fuel + 1, _ =>
      ⟨[], by simp [fill, rewrite, loanEdit], by simp [fill, hits, isLoan]⟩

private theorem rewriteList_fill_loan {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (restored : Value A) (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isLoan ℓ) value = 0) :
    ∀ (values : List (Value A)) (fuel : Nat),
      (∀ value ∈ values, depth (fill ended table value) < fuel) →
      ∃ results, (fillList ended table values).mapM (rewrite true (loanEdit ℓ restored) fuel) =
          some results ∧
        results.map Prod.fst = fillList ended (putOne table ℓ restored) values ∧
        (results.map Prod.snd).flatten.length =
          hitsList true (isLoan ℓ) (fillList ended table values)
  | [], _, _ => ⟨[], rfl, rfl, rfl⟩
  | value :: rest, fuel, shallow => by
      obtain ⟨found, head, headLength⟩ :=
        rewrite_fill_loan restored unfilled filled value fuel (shallow value List.mem_cons_self)
      obtain ⟨results, tail, firsts, tailLength⟩ := rewriteList_fill_loan restored unfilled filled
        rest fuel (fun other member => shallow other (List.mem_cons_of_mem _ member))
      refine ⟨(fill ended (putOne table ℓ restored) value, found) :: results, ?_, ?_, ?_⟩
      · simp only [fillList, List.mapM_cons, head, tail]
        rfl
      · simp only [List.map_cons, firsts, fillList]
      · simp only [List.map_cons, List.flatten_cons, List.length_append, headLength, tailLength,
          fillList, hitsList]
end

mutual
/-- Filling keeps the scanned loans `ℓ` when no ended borrow holds one and no table entry is
one. -/
theorem hits_fill_loan {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isLoan ℓ) value = 0) :
    ∀ value : Value A,
      (∀ id, ended id = true → hits true (isBorrow id) value = hits false (isBorrow id) value ∧
        ∀ payload ∈ payloads id value, hits true (isLoan ℓ) payload = 0) →
      hits true (isLoan ℓ) (fill ended table value) = hits true (isLoan ℓ) value
  | .mutable found child, held => by
      by_cases endedFound : ended found = true
      · have zero := (held found endedFound).2 child (by simp [payloads])
        simp [fill, endedFound, hits, isLoan, zero]
      · simp only [Bool.not_eq_true] at endedFound
        have inner := hits_fill_loan (ended := ended) unfilled filled child (fun id endedId => by
          have other : found ≠ id := fun same => by rw [same, endedId] at endedFound; cases endedFound
          obtain ⟨exposed, _⟩ := held id endedId
          have hidden : hits true (isBorrow id) child = 0 := by
            simpa [hits, isBorrow, other] using exposed
          have shallow := hits_false_le_true (isBorrow id) child
          refine ⟨by omega, fun payload member => ?_⟩
          have empty : (payloads id child).length = 0 := by rw [payloads_length]; omega
          rw [List.length_eq_zero_iff] at empty
          rw [empty] at member
          exact absurd member List.not_mem_nil)
        simp [fill, endedFound, hits, isLoan, inner]
  | .loan found, _ => by
      cases entry : table found with
      | none => simp [fill, entry]
      | some value =>
          have other : found ≠ ℓ := fun same => by rw [same, unfilled] at entry; cases entry
          simp [fill, entry, filled found value entry, hits, isLoan, other]
  | .record declaration fields, held => by
      have inner := hitsList_fill_loan unfilled filled fields (fun id endedId => by
        obtain ⟨exposed, empty⟩ := held id endedId
        exact ⟨by simpa [hits, isBorrow] using exposed, fun payload member =>
          empty payload (by simpa [payloads] using member)⟩)
      simp [fill, hits, isLoan, inner]
  | .bottom, _ | .atom _, _ | .reserved _, _ | .shared _ _, _ => rfl

private theorem hitsList_fill_loan {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isLoan ℓ) value = 0) :
    ∀ values : List (Value A),
      (∀ id, ended id = true →
        hitsList true (isBorrow id) values = hitsList false (isBorrow id) values ∧
        ∀ payload ∈ payloadsList id values, hits true (isLoan ℓ) payload = 0) →
      hitsList true (isLoan ℓ) (fillList ended table values) = hitsList true (isLoan ℓ) values
  | [], _ => rfl
  | value :: rest, held => by
      have head := hits_fill_loan unfilled filled value (fun id endedId => by
        obtain ⟨exposed, empty⟩ := held id endedId
        exact ⟨(split_exposed exposed).1, fun payload member =>
          empty payload (List.mem_append_left _ member)⟩)
      have tail := hitsList_fill_loan unfilled filled rest (fun id endedId => by
        obtain ⟨exposed, empty⟩ := held id endedId
        exact ⟨(split_exposed exposed).2, fun payload member =>
          empty payload (List.mem_append_right _ member)⟩)
      simp only [fillList, hitsList, head, tail]
end

mutual
/-- Filling keeps a loan that no ended borrow holds and no table entry replaces. -/
theorem hits_fill_loan_ge {c : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (unfilled : table c = none) :
    ∀ value : Value A, (∀ id, ended id = true → hits true (isBorrow id) value = 0) →
      hits true (isLoan c) value ≤ hits true (isLoan c) (fill ended table value)
  | .mutable found child, live => by
      have notEnded : ended found = false := by
        cases endedFound : ended found
        · rfl
        · have := live found endedFound
          simp [hits, isBorrow] at this
      have inner := hits_fill_loan_ge (ended := ended) unfilled child (fun id endedId => by
        have other : found ≠ id := fun same => by rw [same, endedId] at notEnded; cases notEnded
        simpa [hits, isBorrow, other] using live id endedId)
      simp [fill, notEnded, hits, isLoan, inner]
  | .loan found, _ => by
      by_cases same : found = c
      · subst same
        simp [fill, unfilled]
      · simp [hits, isLoan, same]
  | .record declaration fields, live => by
      have inner := hitsList_fill_loan_ge unfilled fields (fun id endedId => by
        simpa [hits, isBorrow] using live id endedId)
      simpa [fill, hits, isLoan] using inner
  | .bottom, _ | .atom _, _ | .reserved _, _ | .shared _ _, _ => le_refl _

private theorem hitsList_fill_loan_ge {c : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} (unfilled : table c = none) :
    ∀ values : List (Value A), (∀ id, ended id = true → hitsList true (isBorrow id) values = 0) →
      hitsList true (isLoan c) values ≤ hitsList true (isLoan c) (fillList ended table values)
  | [], _ => le_refl _
  | value :: rest, live => by
      have head := hits_fill_loan_ge unfilled value (fun id endedId => by
        have := live id endedId
        simp only [hitsList] at this
        omega)
      have tail := hitsList_fill_loan_ge unfilled rest (fun id endedId => by
        have := live id endedId
        simp only [hitsList] at this
        omega)
      simp only [fillList, hitsList]
      omega
end

/-! ## One step on filled contexts -/

/-- The first exposed content of a borrow `id` in a context. -/
def payloadOf (context : Context A) (id : LoanId) : Option (Value A) :=
  (payloadsList id (values context)).head?

private theorem payloadsList_eq_singleton {id : LoanId} {context : Context A} {payload : Value A}
    (once : hitsList false (isBorrow id) (values context) = 1)
    (found : payloadOf context id = some payload) :
    payloadsList id (values context) = [payload] := by
  have length := payloadsList_length id (values context)
  rw [once] at length
  unfold payloadOf at found
  match list : payloadsList id (values context), length, found with
  | [single], _, found => simpa [list] using found

/-- The first scan of `endBorrow ℓ` on a filled context finds the filled content of the one
exposed borrow `ℓ`. -/
theorem rewriteUnique_fill_borrow {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} {context : Context A} {payload : Value A}
    (live : ended ℓ = false)
    (filled : ∀ id value, table id = some value → hits false (isBorrow ℓ) value = 0)
    (once : hitsList false (isBorrow ℓ) (values context) = 1)
    (unique : hitsList true (isBorrow ℓ) (values context) = 1)
    (found : payloadOf context ℓ = some payload)
    (shallow : ∀ value ∈ values context, depth (fill ended table value) < 64) :
    rewriteUnique false (borrowEdit ℓ) (fillContext ended table context) =
      some (fill ended table payload, fillContext (endOne ended ℓ) table context) := by
  have mapped := rewriteList_fill_borrow live filled (values context) 64 (unique.trans once.symm)
    shallow
  rw [fillList_eq_map, ← values_fillContext] at mapped
  have flat : ((List.map (fun value =>
      (fill (endOne ended ℓ) table value, (payloads ℓ value).map (fill ended table)))
      (values context)).map Prod.snd).flatten = [fill ended table payload] := by
    rw [List.map_map]
    change ((values context).map fun value => (payloads ℓ value).map (fill ended table)).flatten = _
    rw [← payloadsList_map, payloadsList_eq_singleton once found]
    rfl
  obtain ⟨middle, rewritten, layout, entries⟩ := rewriteUnique_complete mapped flat
  have same : middle = fillContext (endOne ended ℓ) table context := by
    apply context_ext (layout.trans ((shape_fillContext _ _ _).trans (shape_fillContext _ _ _).symm))
    rw [entries, values_fillContext, List.map_map]
    rfl
  rw [rewritten, same]

/-- The second scan of `endBorrow ℓ` on a filled context gives the restored value to the one
scanned loan `ℓ`. -/
theorem rewriteUnique_fill_loan {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} {context : Context A} (restored : Value A)
    (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isLoan ℓ) value = 0)
    (once : hitsList true (isLoan ℓ) (values (fillContext ended table context)) = 1)
    (shallow : ∀ value ∈ values context, depth (fill ended table value) < 64) :
    ∃ found, rewriteUnique true (loanEdit ℓ restored) (fillContext ended table context) =
      some (found, fillContext ended (putOne table ℓ restored) context) := by
  obtain ⟨results, mapped, firsts, length⟩ :=
    rewriteList_fill_loan restored unfilled filled (values context) 64 shallow
  rw [fillList_eq_map, ← values_fillContext] at mapped
  rw [fillList_eq_map, ← values_fillContext, once] at length
  obtain ⟨found, single⟩ : ∃ found, (results.map Prod.snd).flatten = [found] := by
    match list : (results.map Prod.snd).flatten, length with
    | [found], _ => exact ⟨found, rfl⟩
  obtain ⟨next, rewritten, layout, entries⟩ := rewriteUnique_complete mapped single
  refine ⟨found, ?_⟩
  have same : next = fillContext ended (putOne table ℓ restored) context := by
    apply context_ext (layout.trans ((shape_fillContext _ _ _).trans (shape_fillContext _ _ _).symm))
    rw [entries, firsts, values_fillContext, fillList_eq_map]
  rw [rewritten, same]

/-- One restoration step on a filled context. The borrow `ℓ` has not ended and is the one
exposed borrow of its identity; its filled content is clean; its loan is the one scanned loan of
its identity, and no ended borrow holds it. Then `endBorrow ℓ` ends the borrow and gives the
filled content to the loan. -/
theorem endBorrow_fill {ℓ : LoanId} {ended : LoanId → Bool}
    {table : LoanId → Option (Value A)} {context : Context A} {payload : Value A}
    (live : ended ℓ = false) (unfilled : table ℓ = none)
    (filled : ∀ id value, table id = some value → hits true (isBorrow ℓ) value = 0 ∧ Clean value)
    (once : hitsList false (isBorrow ℓ) (values context) = 1)
    (unique : hitsList true (isBorrow ℓ) (values context) = 1)
    (found : payloadOf context ℓ = some payload) (clean : Clean (fill ended table payload))
    (loanOnce : hitsList true (isLoan ℓ) (values context) = 1)
    (held : ∀ id, endOne ended ℓ id = true →
      hitsList true (isBorrow id) (values context) = hitsList false (isBorrow id) (values context) ∧
      ∀ inner ∈ payloadsList id (values context), hits true (isLoan ℓ) inner = 0)
    (shallow : ∀ value ∈ values context, depth (fill ended table value) < 64) :
    endBorrow ℓ (fillContext ended table context) =
      some (fillContext (endOne ended ℓ) (putOne table ℓ (fill ended table payload)) context) := by
  have first := rewriteUnique_fill_borrow live (fun id value entry => by
      have above := hits_false_le_true (isBorrow ℓ) value
      have zero := (filled id value entry).1
      omega) once unique found shallow
  have shallow' : ∀ value ∈ values context, depth (fill (endOne ended ℓ) table value) < 64 :=
    fun value member => Nat.lt_of_le_of_lt
      (depth_fill_mono (fun id endedId => by simp [endOne, endedId]) value) (shallow value member)
  have count : hitsList true (isLoan ℓ) (values (fillContext (endOne ended ℓ) table context)) = 1 := by
    rw [values_fillContext, ← fillList_eq_map, hitsList_fill_loan unfilled
      (fun id value entry => hits_loan_of_clean (filled id value entry).2) (values context) held,
      loanOnce]
  obtain ⟨found', second⟩ := rewriteUnique_fill_loan (fill ended table payload) unfilled
    (fun id value entry => hits_loan_of_clean (filled id value entry).2) count shallow'
  exact (endBorrow_eq_some_iff_steps ℓ _ _).mpr ⟨_, _, found', first, clean, second⟩

/-! ## Forest certificates -/

/-- Membership in a list of identities, as a test. -/
def inList (list : List LoanId) (id : LoanId) : Bool := list.any fun found => decide (found = id)

private theorem inList_iff {list : List LoanId} {id : LoanId} : inList list id = true ↔ id ∈ list := by
  simp [inList]

/-- `first` occurs before `second` in the list. -/
def precedes : List LoanId → LoanId → LoanId → Bool
  | [], _, _ => false
  | head :: rest, first, second =>
      if head = first then inList rest second
      else if head = second then false else precedes rest first second

private theorem precedes_split : ∀ {list : List LoanId} {first second : LoanId},
    precedes list first second = true → ∃ pre post, list = pre ++ second :: post ∧ first ∈ pre
  | [], _, _, before => by simp [precedes] at before
  | head :: rest, first, second, before => by
      unfold precedes at before
      split at before
      · rename_i same
        obtain ⟨pre, post, split⟩ := List.append_of_mem (inList_iff.mp before)
        exact ⟨head :: pre, post, by rw [split]; rfl, same ▸ List.mem_cons_self⟩
      · split at before
        · cases before
        · obtain ⟨pre, post, split, member⟩ := precedes_split before
          exact ⟨head :: pre, post, by rw [split]; rfl, List.mem_cons_of_mem _ member⟩

/-- In a list without duplicates, the prefix before a member is unique. -/
private theorem prefix_unique {id : LoanId} :
    ∀ {pre pre' post post' : List LoanId}, (pre ++ id :: post).Nodup →
      pre ++ id :: post = pre' ++ id :: post' → pre = pre'
  | [], [], _, _, _, _ => rfl
  | [], head :: rest, post, post', nodup, same => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same nodup
      obtain ⟨rfl, tail⟩ := same
      have member : id ∈ post := by rw [tail]; exact List.mem_append_right _ List.mem_cons_self
      exact absurd member (List.nodup_cons.mp nodup).1
  | head :: rest, [], post, post', nodup, same => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at same nodup
      obtain ⟨rfl, -⟩ := same
      exact absurd (List.mem_append_right rest List.mem_cons_self) (List.nodup_cons.mp nodup).1
  | head :: rest, head' :: rest', _, _, nodup, same => by
      simp only [List.cons_append, List.cons.injEq] at same nodup
      obtain ⟨rfl, tail⟩ := same
      rw [prefix_unique (List.nodup_cons.mp nodup).2 tail]

/-- A reborrow forest: each selected identity, child first, with the borrow whose content holds
its loan. `none` puts the loan on the surviving boundary. -/
structure ForestCert where
  entries : List (LoanId × Option LoanId)

namespace ForestCert

/-- The selected identities in the listed order. -/
def selected (cert : ForestCert) : List LoanId := cert.entries.map Prod.fst

/-- The parent slot of the first entry of an identity. -/
def lookupParent : List (LoanId × Option LoanId) → LoanId → Option LoanId
  | [], _ => none
  | (key, parent) :: rest, id => if key = id then parent else lookupParent rest id

private theorem lookupParent_mem : ∀ {entries : List (LoanId × Option LoanId)} {id parent : LoanId},
    lookupParent entries id = some parent → id ∈ entries.map Prod.fst
  | [], _, _, found => by simp [lookupParent] at found
  | (key, slot) :: rest, id, parent, found => by
      unfold lookupParent at found
      split at found
      · rename_i same
        exact List.mem_cons.mpr (Or.inl same.symm)
      · exact List.mem_cons_of_mem _ (lookupParent_mem found)

/-- The parent slot of a selected identity. -/
def parentOf (cert : ForestCert) (id : LoanId) : Option LoanId := lookupParent cert.entries id

private theorem parentOf_selected {cert : ForestCert} {id parent : LoanId}
    (child : cert.parentOf id = some parent) : id ∈ cert.selected :=
  lookupParent_mem child

/-- Add the rebuilt payload of `id` to the table. -/
def rebuildStep (context : Context A) (table : LoanId → Option (Value A)) (id : LoanId) :
    LoanId → Option (Value A) :=
  fun other => if other = id then
    (payloadOf context id).map (fill (fun found => (table found).isSome) table) else table other

/-- The rebuilt payloads, computed in the listed order. -/
def table (cert : ForestCert) (context : Context A) : LoanId → Option (Value A) :=
  cert.selected.foldl (rebuildStep context) fun _ => none

/-- The membership test of a list of ended identities. -/
def endedBy (done : List LoanId) : LoanId → Bool := inList done

/-- The rebuilt payloads of the ended identities. -/
def tableAt (cert : ForestCert) (context : Context A) (done : List LoanId) :
    LoanId → Option (Value A) :=
  fun id => if inList done id then cert.table context id else none

/-- The context after the identities in `done` have ended. -/
def state (cert : ForestCert) (context : Context A) (done : List LoanId) : Context A :=
  fillContext (endedBy done) (cert.tableAt context done) context

/-- The context after every selected identity has ended: each selected borrow is `bottom`, and
each selected loan holds its payload with the one-hole frames of its children filled. -/
def rebuild (cert : ForestCert) (context : Context A) : Context A :=
  cert.state context cert.selected

/-- The checks of one selected identity. -/
def entryOk (cert : ForestCert) (context : Context A) (id : LoanId) : Bool :=
  (match cert.parentOf id with
    | some parent => precedes cert.selected id parent
    | none => true) &&
  hitsList false (isBorrow id) (values context) == 1 &&
  hitsList true (isBorrow id) (values context) == 1 &&
  hitsList true (isLoan id) (values context) == 1 &&
  (match payloadOf context id with
    | some payload => cert.selected.all fun other =>
        hits true (isBorrow other) payload == 0 &&
          hits true (isLoan other) payload == if cert.parentOf other = some id then 1 else 0
    | none => false) &&
  (match cert.table context id with
    | some rebuilt => !hasLoan rebuilt && !hasBottomOrReservation rebuilt &&
        cert.selected.all fun other => hits true (isBorrow other) rebuilt == 0
    | none => false)

/-- The forest check on the whole context. -/
def check (cert : ForestCert) (context : Context A) : Bool :=
  decide cert.selected.Nodup && cert.selected.all (cert.entryOk context)

/-- What a passing check states about one selected identity. -/
structure EntryFacts (cert : ForestCert) (context : Context A) (id : LoanId) : Prop where
  order : ∀ parent, cert.parentOf id = some parent →
    ∃ pre post, cert.selected = pre ++ parent :: post ∧ id ∈ pre
  once : hitsList false (isBorrow id) (values context) = 1
  unique : hitsList true (isBorrow id) (values context) = 1
  loanOnce : hitsList true (isLoan id) (values context) = 1
  payload : ∃ payload, payloadOf context id = some payload ∧
    ∀ other ∈ cert.selected, hits true (isBorrow other) payload = 0 ∧
      hits true (isLoan other) payload = if cert.parentOf other = some id then 1 else 0
  rebuilt : ∃ rebuilt, cert.table context id = some rebuilt ∧ Clean rebuilt ∧
    ∀ other ∈ cert.selected, hits true (isBorrow other) rebuilt = 0

theorem facts_of_check {cert : ForestCert} {context : Context A} (checked : cert.check context = true) :
    cert.selected.Nodup ∧ ∀ id ∈ cert.selected, cert.EntryFacts context id := by
  unfold check at checked
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  refine ⟨checked.1, fun id member => ?_⟩
  have entry := checked.2 id member
  unfold entryOk at entry
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  obtain ⟨⟨⟨⟨⟨order, once⟩, unique⟩, loanOnce⟩, payloadOk⟩, rebuiltOk⟩ := entry
  refine ⟨fun parent child => ?_, once, unique, loanOnce, ?_, ?_⟩
  · rw [child] at order
    exact precedes_split order
  · cases found : payloadOf context id with
    | none => rw [found] at payloadOk; cases payloadOk
    | some payload =>
        rw [found] at payloadOk
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at payloadOk
        exact ⟨payload, rfl, payloadOk⟩
  · cases found : cert.table context id with
    | none => rw [found] at rebuiltOk; cases rebuiltOk
    | some rebuilt =>
        rw [found] at rebuiltOk
        simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at rebuiltOk
        exact ⟨rebuilt, rfl, ⟨rebuiltOk.1.1, rebuiltOk.1.2⟩, rebuiltOk.2⟩

/-! ### The table of rebuilt payloads -/

private theorem foldl_other (context : Context A) :
    ∀ (rest : List LoanId) (table : LoanId → Option (Value A)) (id : LoanId), id ∉ rest →
      rest.foldl (rebuildStep context) table id = table id
  | [], _, _, _ => rfl
  | head :: rest, table, id, outside => by
      have other : id ≠ head := fun same => outside (same ▸ List.mem_cons_self)
      rw [List.foldl_cons, foldl_other context rest _ id (fun member => outside
        (List.mem_cons_of_mem _ member))]
      simp [rebuildStep, other]

private theorem table_split {cert : ForestCert} {context : Context A} {pre post : List LoanId}
    {id : LoanId} (nodup : cert.selected.Nodup) (split : cert.selected = pre ++ id :: post) :
    cert.table context id = (payloadOf context id).map
        (fill (fun found => (pre.foldl (rebuildStep context) (fun _ => none) found).isSome)
          (pre.foldl (rebuildStep context) (fun _ => none))) ∧
      (∀ other ∈ pre, pre.foldl (rebuildStep context) (fun _ => none) other =
        cert.table context other) ∧
      ∀ other, other ∉ pre → pre.foldl (rebuildStep context) (fun _ => none) other = none := by
  rw [split] at nodup
  have outside : id ∉ post := (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1
  unfold table
  rw [split, List.foldl_append, List.foldl_cons]
  refine ⟨?_, fun other member => ?_, fun other outsidePre => ?_⟩
  · rw [foldl_other context post _ id outside]
    simp [rebuildStep]
  · have notId : other ≠ id := fun same =>
      (List.nodup_append.mp nodup).2.2 other member id List.mem_cons_self same
    have notPost : other ∉ post := fun inPost =>
      (List.nodup_append.mp nodup).2.2 other member other (List.mem_cons_of_mem _ inPost) rfl
    rw [foldl_other context post _ other notPost]
    simp [rebuildStep, notId]
  · exact foldl_other context pre _ other outsidePre

/-! ### States -/

private theorem endedBy_congr {first second : List LoanId} (same : ∀ id, id ∈ first ↔ id ∈ second) :
    endedBy first = endedBy second := by
  funext id
  apply Bool.eq_iff_iff.mpr
  simp only [endedBy, inList_iff, same]

private theorem tableAt_congr {cert : ForestCert} {context : Context A} {first second : List LoanId}
    (same : ∀ id, id ∈ first ↔ id ∈ second) :
    cert.tableAt context first = cert.tableAt context second := by
  funext id
  have : inList first id = inList second id := by
    apply Bool.eq_iff_iff.mpr
    simp only [inList_iff, same]
  simp only [tableAt, this]

theorem state_congr {cert : ForestCert} {context : Context A} {first second : List LoanId}
    (same : ∀ id, id ∈ first ↔ id ∈ second) :
    cert.state context first = cert.state context second := by
  unfold state
  rw [endedBy_congr same, tableAt_congr same]

private theorem state_nil (cert : ForestCert) (context : Context A) : cert.state context [] = context := by
  have ended : endedBy [] = fun _ => false := rfl
  have empty : cert.tableAt context [] = fun _ => none := rfl
  rw [state, ended, empty, fillContext_none]

/-- The contexts before a step stay below the scan bound. -/
def ShallowAt (cert : ForestCert) (context : Context A) (done : List LoanId) : Prop :=
  ∀ value ∈ values context,
    depth (fill (endedBy done) (cert.tableAt context done) value) < 64

private theorem shallowAt_congr {cert : ForestCert} {context : Context A} {first second : List LoanId}
    (same : ∀ id, id ∈ first ↔ id ∈ second) (shallow : cert.ShallowAt context first) :
    cert.ShallowAt context second := by
  unfold ShallowAt
  rw [← endedBy_congr same, ← tableAt_congr same]
  exact shallow

/-- Every context before a step of the schedule stays below the scan bound. The context after
the last step is not bounded. -/
def Shallow (cert : ForestCert) (context : Context A) (schedule : List LoanId) : Prop :=
  ∀ k < schedule.length, cert.ShallowAt context (schedule.take k)

/-- A decision procedure for `Shallow`. -/
def shallowCheck (cert : ForestCert) (context : Context A) (schedule : List LoanId) : Bool :=
  (List.range schedule.length).all fun k => (values context).all fun value =>
    decide (depth (fill (endedBy (schedule.take k)) (cert.tableAt context (schedule.take k))
      value) < 64)

theorem shallow_of_check {cert : ForestCert} {context : Context A} {schedule : List LoanId}
    (checked : cert.shallowCheck context schedule = true) : cert.Shallow context schedule := by
  intro k below value member
  unfold shallowCheck at checked
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at checked
  exact checked k below value member

/-- Every child of each scheduled identity is in `done` or earlier in the schedule. -/
def childFirstFrom (cert : ForestCert) : List LoanId → List LoanId → Bool
  | _, [] => true
  | done, id :: rest =>
      (cert.selected.all fun child => !decide (cert.parentOf child = some id) || inList done child) &&
        cert.childFirstFrom (id :: done) rest

/-- Every child ends before its parent. -/
def ChildFirst (cert : ForestCert) (schedule : List LoanId) : Prop :=
  cert.childFirstFrom [] schedule = true

/-- The rebuilt payload of a selected identity is its payload filled by the ended children. -/
theorem table_eq_fill {cert : ForestCert} {context : Context A} {done : List LoanId}
    {id : LoanId} {payload : Value A} (checked : cert.check context = true)
    (member : id ∈ cert.selected) (found : payloadOf context id = some payload)
    (doneSelected : ∀ other ∈ done, other ∈ cert.selected)
    (children : ∀ child ∈ cert.selected, cert.parentOf child = some id → child ∈ done) :
    cert.table context id = some (fill (endedBy done) (cert.tableAt context done) payload) := by
  obtain ⟨nodup, facts⟩ := facts_of_check checked
  obtain ⟨pre, post, split⟩ := List.append_of_mem member
  obtain ⟨atId, inPre, outsidePre⟩ := table_split (context := context) nodup split
  rw [atId, found, Option.map_some]
  congr 1
  obtain ⟨payload', found', props⟩ := (facts id member).payload
  rw [found] at found'
  cases found'
  have preSelected : ∀ other ∈ pre, other ∈ cert.selected := fun other inside =>
    split ▸ List.mem_append_left _ inside
  apply fill_congr
  · intro other seen
    have outside : other ∉ cert.selected := fun selected => seen (props other selected).1
    have notDone : inList done other = false := by
      cases test : inList done other
      · rfl
      · exact absurd (doneSelected other (inList_iff.mp test)) outside
    have notPre : other ∉ pre := fun inside => outside (preSelected other inside)
    simp [endedBy, notDone, outsidePre other notPre]
  · intro other seen
    by_cases selected : other ∈ cert.selected
    · have child : cert.parentOf other = some id := by
        have count := (props other selected).2
        by_contra different
        rw [if_neg different] at count
        exact seen count
      have inDone := children other selected child
      obtain ⟨pre', post', split', inside⟩ := (facts other selected).order id child
      have samePre : pre' = pre := prefix_unique (split' ▸ nodup) (split'.symm.trans split)
      rw [samePre] at inside
      simp [tableAt, inList_iff.mpr inDone, inPre other inside]
    · have notDone : inList done other = false := by
        cases test : inList done other
        · rfl
        · exact absurd (doneSelected other (inList_iff.mp test)) selected
      have notPre : other ∉ pre := fun inside => selected (preSelected other inside)
      simp [tableAt, notDone, outsidePre other notPre]

private theorem parentOf_ne_self {cert : ForestCert} {context : Context A} {id : LoanId}
    (checked : cert.check context = true) (member : id ∈ cert.selected) :
    cert.parentOf id ≠ some id := by
  intro self
  obtain ⟨nodup, facts⟩ := facts_of_check checked
  obtain ⟨pre, post, split, inside⟩ := (facts id member).order id self
  rw [split] at nodup
  exact (List.nodup_append.mp nodup).2.2 id inside id List.mem_cons_self rfl

/-- One step of a child-first schedule: when every child of a selected identity has ended,
`endBorrow` moves the state to the state with that identity ended. -/
theorem endBorrow_state {cert : ForestCert} {context : Context A} {done : List LoanId}
    {id : LoanId} (checked : cert.check context = true) (member : id ∈ cert.selected)
    (fresh : id ∉ done) (doneSelected : ∀ other ∈ done, other ∈ cert.selected)
    (closed : ∀ ended ∈ done, ∀ child ∈ cert.selected, cert.parentOf child = some ended →
      child ∈ done)
    (children : ∀ child ∈ cert.selected, cert.parentOf child = some id → child ∈ done)
    (shallow : cert.ShallowAt context done) :
    endBorrow id (cert.state context done) = some (cert.state context (id :: done)) := by
  obtain ⟨nodup, facts⟩ := facts_of_check checked
  obtain ⟨payload, found, props⟩ := (facts id member).payload
  have rebuilt := table_eq_fill checked member found doneSelected children
  obtain ⟨rebuiltValue, rebuiltEntry, rebuiltClean, rebuiltFree⟩ := (facts id member).rebuilt
  rw [rebuilt] at rebuiltEntry
  cases rebuiltEntry
  have live : endedBy done id = false := by
    cases test : endedBy done id
    · rfl
    · exact absurd (inList_iff.mp test) fresh
  have unfilled : cert.tableAt context done id = none := by simp [tableAt, endedBy] at live ⊢; simp [live]
  have stepped := endBorrow_fill (ended := endedBy done) (table := cert.tableAt context done)
    (context := context) live unfilled
    (fun other value entry => by
      simp only [tableAt] at entry
      split at entry
      · rename_i inside
        have selected := doneSelected other (inList_iff.mp inside)
        obtain ⟨r, entry', clean, free⟩ := (facts other selected).rebuilt
        rw [entry'] at entry
        cases entry
        exact ⟨free id member, clean⟩
      · cases entry)
    (facts id member).once (facts id member).unique found rebuiltClean (facts id member).loanOnce
    (fun other ended => by
      have selected : other ∈ cert.selected := by
        simp only [endOne, Bool.or_eq_true, decide_eq_true_eq] at ended
        rcases ended with same | inside
        · exact same ▸ member
        · exact doneSelected other (inList_iff.mp inside)
      obtain ⟨payload', found', props'⟩ := (facts other selected).payload
      refine ⟨(facts other selected).unique.trans (facts other selected).once.symm,
        fun inner inside => ?_⟩
      rw [payloadsList_eq_singleton (facts other selected).once found'] at inside
      rw [List.mem_singleton.mp inside, (props' id member).2]
      rw [if_neg]
      intro child
      simp only [endOne, Bool.or_eq_true, decide_eq_true_eq] at ended
      rcases ended with same | inside
      · exact parentOf_ne_self checked member (same ▸ child)
      · exact fresh (closed other (inList_iff.mp inside) id member child))
    shallow
  have endedSame : endOne (endedBy done) id = endedBy (id :: done) := by
    funext other
    apply Bool.eq_iff_iff.mpr
    simp only [endOne, endedBy, Bool.or_eq_true, decide_eq_true_eq, inList_iff, List.mem_cons]
  have tableSame : putOne (cert.tableAt context done) id
      (fill (endedBy done) (cert.tableAt context done) payload) = cert.tableAt context (id :: done) := by
    funext other
    by_cases same : other = id
    · subst same
      simp [putOne, tableAt, inList_iff, rebuilt]
    · have : inList (id :: done) other = inList done other := by
        apply Bool.eq_iff_iff.mpr
        simp only [inList_iff, List.mem_cons, same, false_or]
      simp [putOne, tableAt, same, this]
  rw [state, stepped, state, endedSame, tableSame]

/-- A child-first schedule from a closed state restores to the state with the schedule
ended. -/
theorem restore_state {cert : ForestCert} {context : Context A}
    (checked : cert.check context = true) :
    ∀ (schedule done : List LoanId), (∀ other ∈ done, other ∈ cert.selected) →
      (∀ other ∈ schedule, other ∈ cert.selected) → (schedule ++ done).Nodup →
      (∀ ended ∈ done, ∀ child ∈ cert.selected, cert.parentOf child = some ended →
        child ∈ done) →
      cert.childFirstFrom done schedule = true →
      (∀ k < schedule.length, cert.ShallowAt context (schedule.take k ++ done)) →
      restore schedule (cert.state context done) =
        some (cert.state context (schedule ++ done))
  | [], _, _, _, _, _, _, _ => rfl
  | id :: rest, done, doneSelected, scheduled, nodup, closed, order, shallow => by
      simp only [childFirstFrom, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at order
      obtain ⟨ready, order⟩ := order
      have children : ∀ child ∈ cert.selected, cert.parentOf child = some id → child ∈ done :=
        fun child selected parent => by
          rcases ready child selected with different | inside
          · exact absurd parent different
          · exact inList_iff.mp inside
      have fresh : id ∉ done := fun inside =>
        (List.nodup_cons.mp nodup).1 (List.mem_append_right _ inside)
      have step := endBorrow_state checked (scheduled id List.mem_cons_self) fresh doneSelected
        closed children (by simpa using shallow 0 (by simp))
      simp only [restore, Option.bind_eq_bind, step, Option.bind_some]
      rw [restore_state checked rest (id :: done)
        (fun other inside => by
          rcases List.mem_cons.mp inside with rfl | inside
          · exact scheduled other List.mem_cons_self
          · exact doneSelected other inside)
        (fun other inside => scheduled other (List.mem_cons_of_mem _ inside))
        (List.nodup_middle.mpr nodup)
        (fun ended inside child selected parent => by
          rcases List.mem_cons.mp inside with rfl | inside
          · exact List.mem_cons_of_mem _ (children child selected parent)
          · exact List.mem_cons_of_mem _ (closed ended inside child selected parent))
        order
        (fun k below => shallowAt_congr (fun other => by
            simp only [List.take_succ_cons, List.cons_append, List.mem_cons, List.mem_append]
            tauto)
          (shallow (k + 1) (by simp only [List.length_cons]; omega)))]
      congr 1
      apply state_congr
      intro other
      simp only [List.mem_append, List.mem_cons, List.cons_append]
      tauto

/-- D8, sufficiency: within the certified class, every child-first permutation of the selected
identities restores to the one rebuilt context. -/
theorem restore_eq_rebuild_of_check {cert : ForestCert} {context : Context A}
    {schedule : List LoanId} (checked : cert.check context = true)
    (perm : schedule.Perm cert.selected) (order : cert.ChildFirst schedule)
    (shallow : cert.Shallow context schedule) :
    restore schedule context = some (cert.rebuild context) := by
  have nodup := perm.nodup_iff.mpr (facts_of_check checked).1
  have restored := restore_state checked schedule [] (by simp)
    (fun other inside => perm.subset inside) (by simpa using nodup) (by simp) order
    (fun k below => by simpa using shallow k below)
  rw [state_nil] at restored
  rw [restored, rebuild]
  congr 1
  apply state_congr
  intro other
  simp only [List.append_nil]
  exact perm.mem_iff

/-- A parent with a pending child is refused: its payload still holds the child's loan. -/
theorem endBorrow_state_none {cert : ForestCert} {context : Context A} {done : List LoanId}
    {id child : LoanId} (checked : cert.check context = true) (member : id ∈ cert.selected)
    (fresh : id ∉ done) (doneSelected : ∀ other ∈ done, other ∈ cert.selected)
    (childSelected : child ∈ cert.selected) (parent : cert.parentOf child = some id)
    (pending : child ∉ done) (shallow : cert.ShallowAt context done) :
    endBorrow id (cert.state context done) = none := by
  obtain ⟨nodup, facts⟩ := facts_of_check checked
  obtain ⟨payload, found, props⟩ := (facts id member).payload
  cases ended : endBorrow id (cert.state context done) with
  | none => rfl
  | some next =>
      obtain ⟨restored, middle, found', first, clean, -⟩ :=
        (endBorrow_eq_some_iff_steps id _ next).mp ended
      have live : endedBy done id = false := by
        cases test : endedBy done id
        · rfl
        · exact absurd (inList_iff.mp test) fresh
      have scanned := rewriteUnique_fill_borrow (ended := endedBy done)
        (table := cert.tableAt context done) live
        (fun other value entry => by
          simp only [tableAt] at entry
          split at entry
          · rename_i inside
            have selected := doneSelected other (inList_iff.mp inside)
            obtain ⟨r, entry', _, free⟩ := (facts other selected).rebuilt
            rw [entry'] at entry
            cases entry
            have above := hits_false_le_true (isBorrow id) value
            have zero := free id member
            omega
          · cases entry)
        (facts id member).once (facts id member).unique found shallow
      rw [state] at first
      rw [scanned] at first
      cases first
      have unfilled : cert.tableAt context done child = none := by
        have : inList done child = false := by
          cases test : inList done child
          · rfl
          · exact absurd (inList_iff.mp test) pending
        simp [tableAt, this]
      have kept := hits_fill_loan_ge (ended := endedBy done) unfilled payload
        (fun other inside => (props other (doneSelected other (inList_iff.mp inside))).1)
      rw [(props child childSelected).2, if_pos parent, hits_loan_of_clean clean] at kept
      omega

/-- A schedule that ends some parent before one of its children is refused from a closed
state. -/
theorem restore_state_none {cert : ForestCert} {context : Context A}
    (checked : cert.check context = true) :
    ∀ (schedule done : List LoanId), (∀ other ∈ done, other ∈ cert.selected) →
      (∀ other ∈ schedule, other ∈ cert.selected) → (schedule ++ done).Nodup →
      (∀ ended ∈ done, ∀ child ∈ cert.selected, cert.parentOf child = some ended →
        child ∈ done) →
      (∀ k < schedule.length, cert.ShallowAt context (schedule.take k ++ done)) →
      ∀ (pre post : List LoanId) (parent child : LoanId), schedule = pre ++ parent :: post →
        child ∈ cert.selected → cert.parentOf child = some parent → child ∉ pre →
        child ∉ done → restore schedule (cert.state context done) = none
  | [], _, _, _, _, _, _, pre, _, _, _, split, _, _, _, _ => by
      cases pre <;> cases split
  | id :: rest, done, doneSelected, scheduled, nodup, closed, shallow, pre, post, parent, child,
      split, childSelected, isParent, notPre, notDone => by
      have fresh : id ∉ done := fun inside =>
        (List.nodup_cons.mp nodup).1 (List.mem_append_right _ inside)
      have shallowHere : cert.ShallowAt context done := by simpa using shallow 0 (by simp)
      by_cases ready : ∀ other ∈ cert.selected, cert.parentOf other = some id → other ∈ done
      · have step := endBorrow_state checked (scheduled id List.mem_cons_self) fresh doneSelected
          closed ready shallowHere
        simp only [restore, Option.bind_eq_bind, step, Option.bind_some]
        cases pre with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at split
            obtain ⟨rfl, -⟩ := split
            exact absurd (ready child childSelected isParent) notDone
        | cons head pre' =>
            simp only [List.cons_append, List.cons.injEq] at split
            obtain ⟨rfl, rest_split⟩ := split
            exact restore_state_none checked rest (id :: done)
              (fun other inside => by
                rcases List.mem_cons.mp inside with rfl | inside
                · exact scheduled other List.mem_cons_self
                · exact doneSelected other inside)
              (fun other inside => scheduled other (List.mem_cons_of_mem _ inside))
              (List.nodup_middle.mpr nodup)
              (fun ended inside other selected isParent' => by
                rcases List.mem_cons.mp inside with rfl | inside
                · exact List.mem_cons_of_mem _ (ready other selected isParent')
                · exact List.mem_cons_of_mem _ (closed ended inside other selected isParent'))
              (fun k below => shallowAt_congr (fun other => by
                  simp only [List.take_succ_cons, List.cons_append, List.mem_cons,
                    List.mem_append]
                  tauto)
                (shallow (k + 1) (by simp only [List.length_cons]; omega)))
              pre' post parent child rest_split childSelected isParent
              (fun inside => notPre (List.mem_cons_of_mem _ inside))
              (fun inside => by
                rcases List.mem_cons.mp inside with rfl | inside
                · exact notPre List.mem_cons_self
                · exact notDone inside)
      · obtain ⟨other, selected, isParent', notDone'⟩ :
            ∃ other ∈ cert.selected, cert.parentOf other = some id ∧ other ∉ done := by
          by_contra absent
          exact ready fun other selected isParent' => by
            by_contra notIn
            exact absent ⟨other, selected, isParent', notIn⟩
        have refused := endBorrow_state_none checked (scheduled id List.mem_cons_self) fresh
          doneSelected selected isParent' notDone' shallowHere
        simp only [restore, Option.bind_eq_bind, refused, Option.bind_none]

/-- D8, necessity: within the certified class, a schedule that ends a parent before one of its
children is refused with `none`, not restored to a wrong context. -/
theorem restore_eq_none_of_parentFirst {cert : ForestCert} {context : Context A}
    {schedule pre post : List LoanId} {parent child : LoanId}
    (checked : cert.check context = true) (perm : schedule.Perm cert.selected)
    (shallow : cert.Shallow context schedule) (split : schedule = pre ++ parent :: post)
    (isParent : cert.parentOf child = some parent) (later : child ∈ post) :
    restore schedule context = none := by
  have nodup := perm.nodup_iff.mpr (facts_of_check checked).1
  have notPre : child ∉ pre := fun inside => by
    rw [split] at nodup
    exact (List.nodup_append.mp nodup).2.2 child inside child (List.mem_cons_of_mem _ later) rfl
  have refused := restore_state_none checked schedule [] (by simp)
    (fun other inside => perm.subset inside) (by simpa using nodup) (by simp)
    (fun k below => by simpa using shallow k below) pre post parent child split
    (parentOf_selected isParent) isParent notPre (by simp)
  rwa [state_nil] at refused

end ForestCert

/-! ## The check reads no atom -/

mutual
/-- Rename the atoms of a value. -/
def Value.mapAtoms {B : Type} (f : A → B) : Value A → Value B
  | .bottom => .bottom
  | .atom value => .atom (f value)
  | .record declaration fields => .record declaration (Value.mapAtomsList f fields)
  | .mutable id child => .mutable id (Value.mapAtoms f child)
  | .reserved id => .reserved id
  | .loan id => .loan id
  | .shared id payload => .shared id (Value.mapAtoms f payload)

/-- Rename the atoms of a list of values. -/
def Value.mapAtomsList {B : Type} (f : A → B) : List (Value A) → List (Value B)
  | [] => []
  | value :: rest => Value.mapAtoms f value :: Value.mapAtomsList f rest
end

private theorem Value.mapAtomsList_eq_map {B : Type} (f : A → B) :
    ∀ values : List (Value A), Value.mapAtomsList f values = values.map (Value.mapAtoms f)
  | [] => rfl
  | value :: rest => by
      simp only [Value.mapAtomsList, List.map_cons, Value.mapAtomsList_eq_map f rest]

/-- Rename the atoms of a context. -/
def Context.mapAtoms {B : Type} (f : A → B) (context : Context A) : Context B where
  locals := context.locals.map fun entry => (entry.1, entry.2.mapAtoms f)
  callers := context.callers.map fun frame => frame.map fun entry => (entry.1, entry.2.mapAtoms f)
  dummies := context.dummies.map (Value.mapAtoms f)
  roots := context.roots.map (Value.mapAtoms f)
  next := context.next

private theorem values_mapAtoms {B : Type} (f : A → B) (context : Context A) :
    values (context.mapAtoms f) = (values context).map (Value.mapAtoms f) := by
  simp [values, Context.mapAtoms, List.map_flatten, Function.comp_def]

mutual
private theorem hits_mapAtoms {B : Type} (f : A → B) (enter : Bool) {test : Value A → Bool}
    {test' : Value B → Bool} (same : ∀ value, test' (value.mapAtoms f) = test value) :
    ∀ value : Value A, hits enter test' (value.mapAtoms f) = hits enter test value
  | .record declaration fields => by
      have inner := hitsList_mapAtoms f enter same fields
      have top := same (.record declaration fields)
      simp only [Value.mapAtoms] at top
      simp only [Value.mapAtoms, hits, top, inner]
  | .mutable id child => by
      have inner := hits_mapAtoms f enter same child
      have top := same (.mutable id child)
      simp only [Value.mapAtoms] at top
      simp only [Value.mapAtoms, hits, top, inner]
  | .bottom => by have top := same .bottom; simp only [Value.mapAtoms] at top; simp [Value.mapAtoms, hits, top]
  | .atom value => by
      have top := same (.atom value); simp only [Value.mapAtoms] at top; simp [Value.mapAtoms, hits, top]
  | .reserved id => by
      have top := same (.reserved id); simp only [Value.mapAtoms] at top; simp [Value.mapAtoms, hits, top]
  | .loan id => by
      have top := same (.loan id); simp only [Value.mapAtoms] at top; simp [Value.mapAtoms, hits, top]
  | .shared id payload => by
      have top := same (.shared id payload)
      simp only [Value.mapAtoms] at top
      simp [Value.mapAtoms, hits, top]

private theorem hitsList_mapAtoms {B : Type} (f : A → B) (enter : Bool) {test : Value A → Bool}
    {test' : Value B → Bool} (same : ∀ value, test' (value.mapAtoms f) = test value) :
    ∀ values : List (Value A),
      hitsList enter test' (Value.mapAtomsList f values) = hitsList enter test values
  | [] => rfl
  | value :: rest => by
      simp only [Value.mapAtomsList, hitsList, hits_mapAtoms f enter same value,
        hitsList_mapAtoms f enter same rest]
end

private theorem hitsList_mapAtoms' {B : Type} (f : A → B) (enter : Bool) {test : Value A → Bool}
    {test' : Value B → Bool} (same : ∀ value, test' (value.mapAtoms f) = test value)
    (values : List (Value A)) :
    hitsList enter test' (values.map (Value.mapAtoms f)) = hitsList enter test values := by
  rw [← Value.mapAtomsList_eq_map]
  exact hitsList_mapAtoms f enter same values

private theorem isBorrow_mapAtoms {B : Type} (f : A → B) (id : LoanId) (value : Value A) :
    isBorrow id (value.mapAtoms f) = isBorrow id value := by
  cases value <;> rfl

private theorem isLoan_mapAtoms {B : Type} (f : A → B) (id : LoanId) (value : Value A) :
    isLoan id (value.mapAtoms f) = isLoan id value := by
  cases value <;> rfl

private theorem contains_mapAtoms {B : Type} (f : A → B) {test : Value A → Bool}
    {test' : Value B → Bool} (same : ∀ value, test' (value.mapAtoms f) = test value) :
    ∀ (fuel : Nat) (value : Value A), contains test' fuel (value.mapAtoms f) = contains test fuel value
  | 0, _ => rfl
  | fuel + 1, value => by
      have children_map : children (value.mapAtoms f) = (children value).map (Value.mapAtoms f) := by
        cases value <;> simp [children, Value.mapAtoms, Value.mapAtomsList_eq_map]
      simp only [contains, same, children_map, List.any_map, Function.comp_def,
        contains_mapAtoms f same fuel]

private theorem hasLoan_mapAtoms {B : Type} (f : A → B) (value : Value A) :
    hasLoan (value.mapAtoms f) = hasLoan value :=
  contains_mapAtoms f (fun value => by cases value <;> rfl) 64 value

private theorem hasBottomOrReservation_mapAtoms {B : Type} (f : A → B) (value : Value A) :
    hasBottomOrReservation (value.mapAtoms f) = hasBottomOrReservation value :=
  contains_mapAtoms f (fun value => by cases value <;> rfl) 64 value

mutual
private theorem payloads_mapAtoms {B : Type} (f : A → B) (id : LoanId) :
    ∀ value : Value A, payloads id (value.mapAtoms f) = (payloads id value).map (Value.mapAtoms f)
  | .mutable found child => by
      by_cases same : found = id <;> simp [Value.mapAtoms, payloads, same]
  | .record declaration fields => by
      simp only [Value.mapAtoms, payloads]
      exact payloadsList_mapAtoms f id fields
  | .bottom | .atom _ | .reserved _ | .loan _ | .shared _ _ => rfl

private theorem payloadsList_mapAtoms {B : Type} (f : A → B) (id : LoanId) :
    ∀ values : List (Value A),
      payloadsList id (Value.mapAtomsList f values) = (payloadsList id values).map (Value.mapAtoms f)
  | [] => rfl
  | value :: rest => by
      simp only [Value.mapAtomsList, payloadsList, List.map_append, payloads_mapAtoms f id value,
        payloadsList_mapAtoms f id rest]
end

private theorem payloadOf_mapAtoms {B : Type} (f : A → B) (context : Context A) (id : LoanId) :
    payloadOf (context.mapAtoms f) id = (payloadOf context id).map (Value.mapAtoms f) := by
  unfold payloadOf
  rw [values_mapAtoms, ← Value.mapAtomsList_eq_map, payloadsList_mapAtoms, List.head?_map]

mutual
private theorem fill_mapAtoms {B : Type} (f : A → B) (ended : LoanId → Bool)
    (table : LoanId → Option (Value A)) :
    ∀ value : Value A, fill ended (fun id => (table id).map (Value.mapAtoms f)) (value.mapAtoms f) =
      (fill ended table value).mapAtoms f
  | .mutable id child => by
      by_cases endedId : ended id = true
      · simp [Value.mapAtoms, fill, endedId]
      · simp only [Bool.not_eq_true] at endedId
        simp [Value.mapAtoms, fill, endedId, fill_mapAtoms f ended table child]
  | .loan id => by
      cases entry : table id <;> simp [Value.mapAtoms, fill, entry]
  | .record declaration fields => by
      simp only [Value.mapAtoms, fill]
      rw [fillList_mapAtoms f ended table fields]
  | .bottom | .atom _ | .reserved _ | .shared _ _ => rfl

private theorem fillList_mapAtoms {B : Type} (f : A → B) (ended : LoanId → Bool)
    (table : LoanId → Option (Value A)) :
    ∀ values : List (Value A),
      fillList ended (fun id => (table id).map (Value.mapAtoms f)) (Value.mapAtomsList f values) =
        Value.mapAtomsList f (fillList ended table values)
  | [] => rfl
  | value :: rest => by
      simp only [Value.mapAtomsList, fillList, fill_mapAtoms f ended table value,
        fillList_mapAtoms f ended table rest]
end

namespace ForestCert

private theorem rebuildStep_mapAtoms {B : Type} (f : A → B) (context : Context A)
    (table : LoanId → Option (Value A)) (id : LoanId) :
    rebuildStep (context.mapAtoms f) (fun other => (table other).map (Value.mapAtoms f)) id =
      fun other => (rebuildStep context table id other).map (Value.mapAtoms f) := by
  funext other
  unfold rebuildStep
  by_cases same : other = id
  · simp only [same, ↓reduceIte, payloadOf_mapAtoms, Option.map_map, Option.isSome_map]
    cases payloadOf context id with
    | none => rfl
    | some payload =>
        simp only [Option.map_some, Function.comp_apply]
        rw [fill_mapAtoms]
  · simp [same]

private theorem table_mapAtoms {B : Type} (f : A → B) (cert : ForestCert) (context : Context A) :
    cert.table (context.mapAtoms f) = fun id => (cert.table context id).map (Value.mapAtoms f) := by
  unfold table
  have fold : ∀ (ids : List LoanId) (table : LoanId → Option (Value A)),
      ids.foldl (rebuildStep (context.mapAtoms f)) (fun id => (table id).map (Value.mapAtoms f)) =
        fun id => (ids.foldl (rebuildStep context) table id).map (Value.mapAtoms f) := by
    intro ids
    induction ids with
    | nil => intro _; rfl
    | cons head rest ih =>
        intro table
        simp only [List.foldl_cons]
        rw [rebuildStep_mapAtoms, ih]
  exact fold cert.selected fun _ => none

/-- The check never reads an atom. -/
theorem check_mapAtoms {B : Type} (f : A → B) (cert : ForestCert) (context : Context A) :
    cert.check (context.mapAtoms f) = cert.check context := by
  unfold check entryOk
  simp only [values_mapAtoms, hitsList_mapAtoms' f _ (isBorrow_mapAtoms f _),
    hitsList_mapAtoms' f _ (isLoan_mapAtoms f _), payloadOf_mapAtoms, table_mapAtoms]
  congr 1
  refine congrArg (cert.selected.all ·) (funext fun id => ?_)
  rcases payloadOf context id with _ | payload <;> rcases cert.table context id with _ | rebuilt <;>
    simp [hits_mapAtoms f _ (isBorrow_mapAtoms f _), hits_mapAtoms f _ (isLoan_mapAtoms f _),
      hasLoan_mapAtoms, hasBottomOrReservation_mapAtoms]

end ForestCert

/-! ## The landed client -/

open LifecycleLoans (called continuation owner)
open ForestCert

/-- The forest of the client after the accessor call. Each borrow restores into the payload of
the next one, and the receiver loan `0` is on the surviving boundary. -/
def calledForest : ForestCert :=
  ⟨[(⟨6⟩, some ⟨5⟩), (⟨5⟩, some ⟨4⟩), (⟨4⟩, some ⟨3⟩), (⟨3⟩, some ⟨2⟩), (⟨2⟩, some ⟨0⟩),
    (⟨0⟩, none)]⟩

/-- The client with all atoms erased passes the forest check. -/
theorem called_check_erased : calledForest.check (called () () () () ()) = true := by
  decide +kernel

/-- The landed client passes the forest check: the check reads no atom. -/
theorem called_check (i s r c b : A) : calledForest.check (called i s r c b) = true := by
  have erased : (called i s r c b).mapAtoms (fun _ => ()) = called () () () () () := rfl
  rw [← check_mapAtoms (fun _ => ()), erased, called_check_erased]

/-- The client continuation is child first, and every context before one of its steps is
below the scan bound. -/
theorem called_schedule (i s r c b : A) :
    calledForest.ChildFirst continuation ∧ calledForest.Shallow (called i s r c b) continuation :=
  ⟨rfl, shallow_of_check rfl⟩

/-- The continuation restores the owner through the forest law. The owner's resource field
holds the child's value. -/
theorem called_restore (i s r c b : A) :
    restore continuation (called i s r c b) = some (calledForest.rebuild (called i s r c b)) ∧
      (calledForest.rebuild (called i s r c b)).roots =
        [owner i s (.mutable ⟨1⟩ (.atom r)) c b, .loan ⟨1⟩] :=
  ⟨restore_eq_rebuild_of_check (called_check i s r c b) (List.Perm.refl _)
    (called_schedule i s r c b).1 (called_schedule i s r c b).2, rfl⟩

/-- Loan 3 restores into borrow 2, while `lineage` follows the empty-path link to borrow 1. -/
theorem called_parent_not_lineage (i s r c b : A) :
    calledForest.parentOf ⟨3⟩ = some ⟨2⟩ ∧
      lineage (called i s r c b) 16 ⟨6⟩ = [⟨6⟩, ⟨5⟩, ⟨4⟩, ⟨3⟩, ⟨1⟩] ∧
      anchor ⟨3⟩ (called i s r c b) = some (.borrow ⟨1⟩, []) :=
  ⟨rfl, rfl, rfl⟩

/-- Ending borrow 5 before its child 6 is refused. -/
theorem called_parent_first_refused (i s r c b : A) :
    restore [⟨5⟩, ⟨6⟩, ⟨4⟩, ⟨3⟩, ⟨2⟩, ⟨0⟩] (called i s r c b) = none :=
  restore_eq_none_of_parentFirst (pre := []) (post := [⟨6⟩, ⟨4⟩, ⟨3⟩, ⟨2⟩, ⟨0⟩])
    (child := ⟨6⟩) (called_check i s r c b) (by decide) (shallow_of_check rfl) rfl rfl
    List.mem_cons_self

/-! ## Lens laws -/

/-- PutGet: when the exposed borrow `ℓ` holds a clean value, ending it ends the borrow and gives
that value to the one scanned loan `ℓ`. -/
theorem endBorrow_putGet {ℓ : LoanId} {context : Context A} {written : Value A}
    (once : hitsList false (isBorrow ℓ) (values context) = 1)
    (unique : hitsList true (isBorrow ℓ) (values context) = 1)
    (found : payloadOf context ℓ = some written) (clean : Clean written)
    (loanOnce : hitsList true (isLoan ℓ) (values context) = 1)
    (shallow : ∀ value ∈ values context, depth value < 64) :
    endBorrow ℓ context =
      some (fillContext (endOne (fun _ => false) ℓ) (putOne (fun _ => none) ℓ written) context) := by
  have stepped := endBorrow_fill (ended := fun _ => false) (table := fun _ => none)
    (context := context) rfl rfl (fun _ _ entry => by cases entry) once unique found
    (by rwa [fill_none]) loanOnce
    (fun id ended => by
      have same : id = ℓ := by simpa [endOne] using ended
      subst same
      refine ⟨unique.trans once.symm, fun inner inside => ?_⟩
      rw [payloadsList_eq_singleton once found] at inside
      rw [List.mem_singleton.mp inside]
      exact hits_loan_of_clean clean)
    (fun value member => by rw [fill_none]; exact shallow value member)
  rwa [fillContext_none, fill_none] at stepped

/-! ### GetPut -/

private theorem hits_zero_of_contains' {enter : Bool} {test probe : Value A → Bool}
    (covers : ∀ value, test value = true → probe value = true) :
    ∀ (fuel : Nat) (value : Value A), contains probe fuel value = false →
      hits enter test value = 0
  | 0, _, absent => by simp [contains] at absent
  | fuel + 1, value, absent => by
      have top : probe value = false := (Bool.or_eq_false_iff.mp absent).1
      have below : ∀ child ∈ children value, contains probe fuel child = false := by
        have noChild := (Bool.or_eq_false_iff.mp absent).2
        simpa only [List.any_eq_false, Bool.not_eq_true] using noChild
      have miss : test value = false := by
        cases matched : test value
        · rfl
        · rw [covers value matched] at top
          exact absurd top (by decide)
      cases value with
      | record declaration fields =>
          have all : ∀ list : List (Value A), (∀ child ∈ list, contains probe fuel child = false) →
              hitsList enter test list = 0 := by
            intro list
            induction list with
            | nil => intro _; rfl
            | cons head rest induction =>
                intro clean
                simp only [hitsList,
                  hits_zero_of_contains' covers fuel head (clean head List.mem_cons_self),
                  induction (fun child member => clean child (List.mem_cons_of_mem _ member))]
          simp only [hits, miss, Bool.false_eq_true, ↓reduceIte]
          exact all fields (by simpa only [children] using below)
      | mutable id child =>
          have zero := hits_zero_of_contains' (enter := enter) covers fuel child
            (below child (by simp [children]))
          cases enter <;> simp [hits, miss, zero]
      | bottom | atom _ | reserved _ | loan _ | shared _ _ => simp [hits, miss]

private theorem loanId_beq_self : ∀ id : LoanId, (id == id) = true
  | ⟨index⟩ => by
    change (index == index) = true
    exact beq_self_eq_true index

/-- A value without the identity has no borrow and no loan of it. -/
private theorem hits_zero_of_hasId {id : LoanId} {value : Value A} (absent : hasId id value = false)
    (enter : Bool) :
    hits enter (isBorrow id) value = 0 ∧ hits enter (isLoan id) value = 0 :=
  ⟨hits_zero_of_contains' (fun candidate matched => by
      cases candidate <;> simp_all [isBorrow, loanId_beq_self]) 64 value absent,
    hits_zero_of_contains' (fun candidate matched => by
      cases candidate <;> simp_all [isLoan, loanId_beq_self]) 64 value absent⟩

private theorem fresh_spec {context : Context A} {id : LoanId} (found : fresh context = some id) :
    id = ⟨context.next⟩ ∧ ∀ value ∈ values context, hasId id value = false := by
  unfold fresh at found
  simp only at found
  split at found
  · cases found
  · rename_i absent
    cases found
    refine ⟨rfl, fun value member => ?_⟩
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at absent
    exact absent value member

/-- A value with no scanned borrow or loan of `id` is fixed by any filling for `id` alone. -/
private theorem fill_fixed {id : LoanId} {written : Value A} {value : Value A}
    (borrowFree : hits true (isBorrow id) value = 0) (loanFree : hits true (isLoan id) value = 0) :
    fill (endOne (fun _ => false) id) (putOne (fun _ => none) id written) value = value := by
  refine (fill_congr value ?_ ?_).trans (fill_none value)
  · intro other seen
    have different : other ≠ id := fun same => seen (same ▸ borrowFree)
    simp [endOne, different]
  · intro other seen
    have different : other ≠ id := fun same => seen (same ▸ loanFree)
    simp [putOne, different]

/-- A plugged hole: if filling fixes one plug, it fixes every frame of the hole. -/
private theorem fill_plug {ended : LoanId → Bool} {table : LoanId → Option (Value A)} :
    ∀ (hole : Hole A) {old : Value A}, fill ended table (hole.plug old) = hole.plug old →
      ∀ new, fill ended table (hole.plug new) = hole.plug (fill ended table new)
  | .here, _, _, _ => rfl
  | .field declaration before hole after, old, fixed, new => by
      simp only [Hole.plug, fill, fillList_eq_map, List.map_append, List.map_cons,
        Value.record.injEq, true_and] at fixed ⊢
      have length : (before.map (fill ended table)).length = before.length := List.length_map _
      obtain ⟨front, rest⟩ := List.append_inj fixed length
      simp only [List.cons.injEq] at rest
      rw [front, rest.2, fill_plug hole rest.1 new]
  | .content id hole, old, fixed, new => by
      simp only [Hole.plug, fill] at fixed ⊢
      split at fixed
      · cases fixed
      · rename_i live
        simp only [live, Bool.false_eq_true, ↓reduceIte, Value.mutable.injEq, true_and] at fixed ⊢
        rw [fill_plug hole fixed new]

/-- A plugged hole does not raise the scanned borrows of an identity beyond the plug. -/
private theorem hits_plug_borrow_le {enter : Bool} {id : LoanId} :
    ∀ (hole : Hole A) (old new : Value A),
      hits enter (isBorrow id) (hole.plug new) ≤
        hits enter (isBorrow id) (hole.plug old) + hits enter (isBorrow id) new
  | .here, _, _ => by simp [Hole.plug]
  | .field declaration before hole after, old, new => by
      have inner := hits_plug_borrow_le (enter := enter) (id := id) hole old new
      simp only [Hole.plug, hits, isBorrow, Bool.false_eq_true, ↓reduceIte, hitsList_append,
        hitsList]
      omega
  | .content found hole, old, new => by
      have inner := hits_plug_borrow_le (enter := enter) (id := id) hole old new
      by_cases same : found = id <;> cases enter <;> simp [Hole.plug, hits, isBorrow, same] at inner ⊢
      all_goals omega

/-- A ready focus is a one-hole context: the view sits in the hole, and the rebuild plugs it. -/
theorem focus_hole : ∀ {steps : List Step} {source value : Value A} {back : Value A → Value A},
    focus steps source = some (.ready value back) →
      ∃ hole : Hole A, source = hole.plug value ∧ ∀ new, back new = hole.plug new
  | [], source, value, back, found => by
      simp only [focus, Option.some.injEq, Focus.ready.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨.here, rfl, fun _ => rfl⟩
  | .deref :: rest, .mutable id child, value, back, found => by
      simp only [focus, Option.bind_eq_bind] at found
      cases inner : focus rest child with
      | none => simp [inner] at found
      | some result =>
          cases result with
          | ready child' back' =>
              simp only [inner, Option.bind_some, Option.pure_def, Option.some.injEq,
                Focus.ready.injEq] at found
              obtain ⟨rfl, rfl⟩ := found
              obtain ⟨hole, plugged, backs⟩ := focus_hole inner
              exact ⟨.content id hole, by rw [plugged]; rfl, fun new => by
                simp only [Hole.plug, backs]⟩
          | activate id' => simp [inner] at found
  | .deref :: _, .reserved _, _, _, found => by simp [focus] at found
  | .field declaration index :: rest, .record actual fields, value, back, found => by
      simp only [focus, Option.bind_eq_bind] at found
      split at found
      · cases found
      · rename_i same
        cases entry : fields[index]? with
        | none => simp [entry] at found
        | some field =>
            cases inner : focus rest field with
            | none => simp [entry, inner] at found
            | some result =>
                cases result with
                | ready child' back' =>
                    simp only [entry, inner, Option.bind_some, Option.pure_def, Option.some.injEq,
                      Focus.ready.injEq] at found
                    obtain ⟨rfl, rfl⟩ := found
                    obtain ⟨hole, plugged, backs⟩ := focus_hole inner
                    obtain ⟨bound, at_index⟩ := List.getElem?_eq_some_iff.mp entry
                    have split : fields = fields.take index ++ field :: fields.drop (index + 1) := by
                      rw [← at_index, List.getElem_cons_drop, List.take_append_drop]
                    have declarationSame : declaration = actual := Classical.not_not.mp same
                    subst declarationSame
                    refine ⟨.field declaration (fields.take index) hole (fields.drop (index + 1)),
                      ?_, fun new => ?_⟩
                    · simp only [Hole.plug, ← plugged]
                      exact congrArg _ split
                    · simp only [Hole.plug, backs, List.set_eq_take_append_cons_drop, bound,
                        ↓reduceIte]
                | activate id' => simp [entry, inner] at found
  | .deref :: _, .bottom, _, _, found | .deref :: _, .atom _, _, _, found
  | .deref :: _, .record _ _, _, _, found | .deref :: _, .loan _, _, _, found
  | .deref :: _, .shared _ _, _, _, found => by simp [focus] at found
  | .field _ _ :: _, .bottom, _, _, found | .field _ _ :: _, .atom _, _, _, found
  | .field _ _ :: _, .mutable _ _, _, _, found | .field _ _ :: _, .reserved _, _, _, found
  | .field _ _ :: _, .loan _, _, _, found | .field _ _ :: _, .shared _ _, _, _, found => by
      simp [focus] at found

/-- A successful access reads a ready focus of a local in the accessed context. -/
theorem access_ready {place : BorrowOrigins.Place} :
    ∀ {fuel : Nat} {context accessed : Context A} {value : Value A} {back : Value A → Value A}
      {index : Nat}, access place fuel context = some (value, back, index, accessed) →
      ∃ source, getLocal index accessed.locals = some source ∧
        focus (path place).2 source = some (.ready value back)
  | 0, _, _, _, _, _, found => by simp [access] at found
  | fuel + 1, context, accessed, value, back, index, found => by
      simp only [access, Option.bind_eq_bind] at found
      cases local_eq : getLocal (path place).1 context.locals with
      | none => simp [local_eq] at found
      | some source =>
          cases focused : focus (path place).2 source with
          | none => simp [local_eq, focused] at found
          | some result =>
              cases result with
              | ready child back' =>
                  simp only [local_eq, focused, Option.bind_some, Option.pure_def,
                    Option.some.injEq, Prod.mk.injEq] at found
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := found
                  exact ⟨source, local_eq, focused⟩
              | activate id =>
                  simp only [local_eq, focused, Option.bind_some] at found
                  cases activated : activate id context with
                  | none => simp [activated] at found
                  | some next =>
                      simp only [activated, Option.bind_some] at found
                      exact access_ready found

private theorem getLocal_mem : ∀ {index : Nat} {locals : Locals A} {value : Value A},
    getLocal index locals = some value → value ∈ locals.map Prod.snd
  | _, [], _, found => by simp [getLocal] at found
  | index, (key, entry) :: rest, value, found => by
      unfold getLocal at found
      split at found
      · cases found
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (getLocal_mem found)

private theorem getLocal_putLocal_ne {index other : Nat} (different : other ≠ index) (value : Value A) :
    ∀ {locals locals' : Locals A}, putLocal index value locals = some locals' →
      getLocal other locals' = getLocal other locals
  | [], _, put => by simp [putLocal] at put
  | (key, old) :: rest, locals', put => by
      unfold putLocal at put
      split at put
      · rename_i same
        cases put
        subst same
        have notKey : ¬ key = other := fun same => different same.symm
        simp [getLocal, notKey]
      · rename_i notSame
        cases inner : putLocal index value rest with
        | none => simp [inner] at put
        | some rest' =>
            simp only [inner, Option.map_eq_map, Option.map_some, Option.some.injEq] at put
            subst put
            simp only [getLocal]
            split
            · rfl
            · exact getLocal_putLocal_ne different value inner

private theorem putLocal_self : ∀ {index : Nat} {locals : Locals A} {value : Value A},
    getLocal index locals = some value → putLocal index value locals = some locals
  | _, [], _, found => by simp [getLocal] at found
  | index, (key, entry) :: rest, value, found => by
      unfold getLocal at found
      unfold putLocal
      split at found
      · rename_i same
        cases found
        simp [same]
      · rename_i notSame
        simp [notSame, putLocal_self found]

private theorem putLocal_split {index : Nat} {value : Value A} :
    ∀ {locals locals' : Locals A}, putLocal index value locals = some locals' →
      ∃ pre post old, getLocal index locals = some old ∧
        locals.map Prod.snd = pre ++ old :: post ∧ locals'.map Prod.snd = pre ++ value :: post
  | [], _, put => by simp [putLocal] at put
  | (key, old) :: rest, locals', put => by
      unfold putLocal at put
      split at put
      · rename_i same
        cases put
        exact ⟨[], rest.map Prod.snd, old, by simp [getLocal, same], rfl, rfl⟩
      · rename_i notSame
        cases inner : putLocal index value rest with
        | none => simp [inner] at put
        | some rest' =>
            simp only [inner, Option.map_eq_map, Option.map_some, Option.some.injEq] at put
            subst put
            obtain ⟨pre, post, found, got, before, after⟩ := putLocal_split inner
            exact ⟨old :: pre, post, found, by simp [getLocal, notSame, got],
              by simp [before], by simp [after]⟩

private theorem fillLocals_putLocal {ended : LoanId → Bool} {table : LoanId → Option (Value A)}
    {index : Nat} {value : Value A} :
    ∀ {locals locals' : Locals A}, putLocal index value locals = some locals' →
      putLocal index (fill ended table value) (fillLocals ended table locals) =
        some (fillLocals ended table locals')
  | [], _, put => by simp [putLocal] at put
  | (key, old) :: rest, locals', put => by
      unfold putLocal at put
      split at put
      · rename_i same
        cases put
        simp [putLocal, fillLocals, same]
      · rename_i notSame
        cases inner : putLocal index value rest with
        | none => simp [inner] at put
        | some rest' =>
            simp only [inner, Option.map_eq_map, Option.map_some, Option.some.injEq] at put
            subst put
            have step := fillLocals_putLocal (ended := ended) (table := table) inner
            simp only [fillLocals] at step ⊢
            simp [putLocal, notSame, step]

private theorem payloadsList_nil {id : LoanId} {values : List (Value A)}
    (absent : hitsList false (isBorrow id) values = 0) : payloadsList id values = [] := by
  have length := payloadsList_length id values
  rw [absent] at length
  exact List.length_eq_zero_iff.mp length

private theorem hitsList_zero {enter : Bool} {test : Value A → Bool} :
    ∀ {values : List (Value A)}, (∀ value ∈ values, hits enter test value = 0) →
      hitsList enter test values = 0
  | [], _ => rfl
  | value :: rest, zero => by
      simp only [hitsList, zero value List.mem_cons_self,
        hitsList_zero (fun other member => zero other (List.mem_cons_of_mem _ member))]

private theorem fillLocals_fixed {ended : LoanId → Bool} {table : LoanId → Option (Value A)} :
    ∀ {locals : Locals A}, (∀ value ∈ locals.map Prod.snd, fill ended table value = value) →
      fillLocals ended table locals = locals
  | [], _ => rfl
  | (key, value) :: rest, fixed => by
      have head := fixed value List.mem_cons_self
      have tail := fillLocals_fixed (locals := rest) fun other member =>
        fixed other (List.mem_cons_of_mem _ member)
      simp only [fillLocals, List.map_cons] at tail ⊢
      rw [head, tail]

/-- `borrow` of a view that is not a loan or a shared loan, after access. -/
theorem borrow_mutable_eq {destination : Nat} {place : BorrowOrigins.Place}
    {context accessed : Context A} {view : Value A} {back : Value A → Value A} {index : Nat}
    (accessedEq : access place 16 context = some (view, back, index, accessed))
    (clean : Clean view) :
    borrow destination .mutable place context =
      (fresh accessed).bind fun id =>
        (putLocal index (back (.loan id)) accessed.locals).bind fun locals =>
          assign destination (.mutable id view) { accessed with locals, next := accessed.next + 1 } := by
  have noBottom : hasBottomOrReservation view = false := clean.2
  unfold borrow
  simp only [accessedEq, Option.bind_eq_bind, Option.bind_some, noBottom, Bool.false_eq_true,
    ↓reduceIte]
  cases view with
  | loan id => exact absurd clean.1 (by simp [hasLoan, contains])
  | shared id payload => exact absurd clean.1 (by simp [hasLoan, contains])
  | _ => rfl

/-- GetPut: borrowing a clean view and closing the borrow at once restores the source. The
result is the accessed context up to the pushed dummy, the destination local set to `bottom`,
and the identity counter `next`. When the destination held `bottom`, the locals are unchanged. -/
theorem borrow_endBorrow_getPut {destination : Nat} {place : BorrowOrigins.Place}
    {context opened accessed : Context A} {view : Value A} {back : Value A → Value A}
    {index : Nat} {old : Value A}
    (accessedEq : access place 16 context = some (view, back, index, accessed))
    (clean : Clean view) (distinct : destination ≠ index)
    (target : getLocal destination accessed.locals = some old)
    (openedEq : borrow destination .mutable place context = some opened)
    (shallow : ∀ value ∈ values opened, depth value < 64) :
    ∃ locals, putLocal destination .bottom accessed.locals = some locals ∧
      endBorrow ⟨accessed.next⟩ opened =
        some ⟨locals, accessed.callers, old :: accessed.dummies, accessed.roots,
          accessed.next + 1⟩ := by
  obtain ⟨source, sourceEq, focused⟩ := access_ready accessedEq
  obtain ⟨hole, plugged, backs⟩ := focus_hole focused
  rw [borrow_mutable_eq accessedEq clean] at openedEq
  cases freshEq : fresh accessed with
  | none => simp [freshEq] at openedEq
  | some id =>
  obtain ⟨idEq, absent⟩ := fresh_spec freshEq
  cases put1 : putLocal index (back (.loan id)) accessed.locals with
  | none => simp [freshEq, put1] at openedEq
  | some locals1 =>
  simp only [freshEq, put1, Option.bind_some] at openedEq
  have old1 : getLocal destination locals1 = some old :=
    (getLocal_putLocal_ne distinct _ put1).trans target
  cases put2 : putLocal destination (.mutable id view) locals1 with
  | none =>
      unfold assign at openedEq
      cases old <;> simp_all
  | some locals2 =>
  have openedShape : opened =
      (⟨locals2, accessed.callers, old :: accessed.dummies, accessed.roots, accessed.next + 1⟩ : Context A) := by
    unfold assign at openedEq
    cases old <;> simp_all
  subst openedShape
  -- every accessed value lacks the identity
  have memValues : ∀ value, (value ∈ accessed.locals.map Prod.snd ∨
      value ∈ accessed.callers.flatten.map Prod.snd ∨ value ∈ accessed.dummies ∨
      value ∈ accessed.roots) → value ∈ values accessed := by
    intro value member
    simp only [values, List.mem_append]
    tauto
  have inAccessed : ∀ value ∈ accessed.locals.map Prod.snd, value ∈ values accessed :=
    fun value member => memValues value (Or.inl member)
  have zero : ∀ value ∈ values accessed, ∀ enter,
      hits enter (isBorrow id) value = 0 ∧ hits enter (isLoan id) value = 0 :=
    fun value member enter => hits_zero_of_hasId (absent value member) enter
  have sourceMember := inAccessed source (getLocal_mem sourceEq)
  have oldMember := inAccessed old (getLocal_mem target)
  have sourceLoan := (zero source sourceMember true).2
  rw [plugged, hits_plug (loan_framesMiss id) view hole hole.within_true] at sourceLoan
  have viewLoan : hits true (isLoan id) view = 0 := by omega
  have besideLoan : hole.beside true (isLoan id) = 0 := by omega
  have plugLoan : hits true (isLoan id) (hole.plug (.loan id)) = 1 := by
    rw [hits_plug (loan_framesMiss id) (.loan id) hole hole.within_true, besideLoan]
    simp [hits, isLoan]
  have plugBorrow (enter : Bool) : hits enter (isBorrow id) (hole.plug (.loan id)) = 0 := by
    have below := hits_plug_borrow_le (enter := enter) (id := id) hole view (.loan id)
    rw [← plugged, (zero source sourceMember enter).1] at below
    simp [hits, isBorrow] at below
    omega
  obtain ⟨pre1, post1, o1, got1, before1, after1⟩ := putLocal_split put1
  rw [sourceEq] at got1
  cases got1
  obtain ⟨pre2, post2, o2, got2, before2, after2⟩ := putLocal_split put2
  rw [old1] at got2
  cases got2
  -- counts over the opened context
  have restZero : ∀ value ∈ accessed.callers.flatten.map Prod.snd ++ old :: accessed.dummies ++
      accessed.roots, ∀ enter, hits enter (isBorrow id) value = 0 ∧ hits enter (isLoan id) value = 0 := by
    intro value member enter
    simp only [List.mem_append, List.mem_cons] at member
    rcases member with (inCallers | rfl | inDummies) | inRoots
    · exact zero value (memValues value (Or.inr (Or.inl inCallers))) enter
    · exact zero _ oldMember enter
    · exact zero value (memValues value (Or.inr (Or.inr (Or.inl inDummies)))) enter
    · exact zero value (memValues value (Or.inr (Or.inr (Or.inr inRoots)))) enter
  have preZero : ∀ value ∈ pre1 ++ post1, ∀ enter,
      hits enter (isBorrow id) value = 0 ∧ hits enter (isLoan id) value = 0 := by
    intro value member enter
    apply zero value (inAccessed value _) enter
    rw [before1]
    simp only [List.mem_append, List.mem_cons] at member ⊢
    tauto
  have valuesOpened : values (⟨locals2, accessed.callers, old :: accessed.dummies, accessed.roots, accessed.next + 1⟩ : Context A) =
      pre2 ++ .mutable id view :: post2 ++
        (accessed.callers.flatten.map Prod.snd ++ old :: accessed.dummies ++ accessed.roots) := by
    simp only [values, after2, List.append_assoc]
  have locals1Count (enter : Bool) (test : LoanId → Value A → Bool)
      (rest : ∀ value ∈ pre1 ++ post1, hits enter (test id) value = 0) :
      hitsList enter (test id) (pre2 ++ post2) + hits enter (test id) old =
        hits enter (test id) (hole.plug (.loan id)) := by
    have whole := congrArg (hitsList enter (test id)) (before2.symm.trans after1)
    rw [backs] at whole
    simp only [hitsList_append, hitsList] at whole ⊢
    have prePart := hitsList_zero (enter := enter) (test := test id) (values := pre1)
      fun value member => rest value (List.mem_append_left _ member)
    have postPart := hitsList_zero (enter := enter) (test := test id) (values := post1)
      fun value member => rest value (List.mem_append_right _ member)
    omega
  have borrowCount (enter : Bool) :
      hitsList enter (isBorrow id) (values (⟨locals2, accessed.callers, old :: accessed.dummies, accessed.roots, accessed.next + 1⟩ : Context A)) = 1 := by
    have counted := locals1Count enter isBorrow fun value member => (preZero value member enter).1
    rw [plugBorrow enter, (zero old oldMember enter).1] at counted
    have restPart := hitsList_zero (enter := enter) (test := isBorrow id)
      fun value member => (restZero value member enter).1
    rw [valuesOpened, hitsList_append _ _ (pre2 ++ _ :: post2), restPart]
    simp only [hitsList_append, hitsList] at counted ⊢
    simp [hits, isBorrow]
    omega
  have loanCount : hitsList true (isLoan id) (values (⟨locals2, accessed.callers, old :: accessed.dummies, accessed.roots, accessed.next + 1⟩ : Context A)) = 1 := by
    have counted := locals1Count true isLoan fun value member => (preZero value member true).2
    rw [plugLoan, (zero old oldMember true).2] at counted
    have restPart := hitsList_zero (enter := true) (test := isLoan id)
      fun value member => (restZero value member true).2
    rw [valuesOpened, hitsList_append _ _ (pre2 ++ _ :: post2), restPart]
    simp only [hitsList_append, hitsList] at counted ⊢
    simp [hits, isLoan, viewLoan]
    omega
  have payloadOpened : payloadOf (⟨locals2, accessed.callers, old :: accessed.dummies, accessed.roots, accessed.next + 1⟩ : Context A) id = some view := by
    have counted := locals1Count false isBorrow fun value member => (preZero value member false).1
    rw [plugBorrow false, (zero old oldMember false).1] at counted
    simp only [hitsList_append] at counted
    unfold payloadOf
    rw [valuesOpened, payloadsList_append, payloadsList_append,
      payloadsList_nil (by omega : hitsList false (isBorrow id) pre2 = 0),
      payloadsList_nil (hitsList_zero fun value member => (restZero value member false).1)]
    simp [payloadsList, payloads, payloadsList_nil (by omega : hitsList false (isBorrow id) post2 = 0)]
  have restored := endBorrow_putGet (borrowCount false) (borrowCount true) payloadOpened clean
    loanCount shallow
  -- the filled context
  have fixed : ∀ value ∈ values accessed,
      fill (endOne (fun _ => false) id) (putOne (fun _ => none) id view) value = value :=
    fun value member => fill_fixed (zero value member true).1 (zero value member true).2
  have sourceFixed := fixed source sourceMember
  rw [plugged] at sourceFixed
  have backFilled : fill (endOne (fun _ => false) id) (putOne (fun _ => none) id view)
      (back (.loan id)) = source := by
    rw [backs, fill_plug hole sourceFixed, plugged]
    simp [fill, putOne]
  have locals1Filled := fillLocals_putLocal
    (ended := endOne (fun _ => false) id) (table := putOne (fun _ => none) id view) put1
  rw [backFilled, fillLocals_fixed (fun value member => fixed value (inAccessed value member)),
    putLocal_self sourceEq] at locals1Filled
  have locals2Filled := fillLocals_putLocal
    (ended := endOne (fun _ => false) id) (table := putOne (fun _ => none) id view) put2
  rw [← Option.some.inj locals1Filled] at locals2Filled
  have bottomFilled : fill (endOne (fun _ => false) id) (putOne (fun _ => none) id view)
      (.mutable id view) = .bottom := by simp [fill, endOne]
  rw [bottomFilled] at locals2Filled
  refine ⟨_, locals2Filled, ?_⟩
  rw [← idEq, restored]
  congr 1
  simp only [fillContext, Context.mk.injEq, List.map_cons, true_and]
  refine ⟨?_, ?_, ?_, trivial⟩
  · conv_rhs => rw [← List.map_id accessed.callers]
    apply List.map_congr_left
    intro frame member
    apply fillLocals_fixed
    intro value inside
    obtain ⟨entry, entryMember, rfl⟩ := List.mem_map.mp inside
    exact fixed _ (memValues _ (Or.inr (Or.inl
      (List.mem_map_of_mem (List.mem_flatten.mpr ⟨frame, member, entryMember⟩)))))
  · rw [fixed old oldMember]
    congr 1
    conv_rhs => rw [← List.map_id accessed.dummies]
    exact List.map_congr_left fun value member =>
      fixed value (memValues value (Or.inr (Or.inr (Or.inl member))))
  · conv_rhs => rw [← List.map_id accessed.roots]
    exact List.map_congr_left fun value member =>
      fixed value (memValues value (Or.inr (Or.inr (Or.inr member))))

/-- A view whose record holds a loan, and a view whose record holds a shared loan. Each is lent
to a borrow in a dummy. -/
def nestedViews : Context Unit :=
  { locals := [(1, .record 0 [.loan ⟨0⟩]), (2, .bottom), (3, .record 0 [.shared ⟨1⟩ (.atom ())]),
      (4, .bottom)]
    callers := [], dummies := [.mutable ⟨0⟩ (.atom ()), .reserved ⟨1⟩], roots := [], next := 2 }

/-- P9: `borrow` admits a view with a nested loan or shared loan, and closing that borrow at
once is refused. So GetPut needs its clean premise on the view. -/
theorem nested_view_refused :
    (borrow 2 .mutable (.local 1) nestedViews).isSome = true ∧
      (borrow 2 .mutable (.local 1) nestedViews).bind (endBorrow ⟨2⟩) = none ∧
      (borrow 4 .mutable (.local 3) nestedViews).isSome = true ∧
      (borrow 4 .mutable (.local 3) nestedViews).bind (endBorrow ⟨2⟩) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restore_eq_foldlM' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restore_eq_foldlM

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restore_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restore_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fill' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fill

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fillList' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fillList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fillLocals' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fillLocals

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fillContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fillContext

/-- info: 'Minerva.Verification.Issy.BorrowLoans.payloads' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.payloads

/-- info: 'Minerva.Verification.Issy.BorrowLoans.payloadsList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.payloadsList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fill_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fill_congr

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endOne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endOne

/-- info: 'Minerva.Verification.Issy.BorrowLoans.putOne' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.putOne

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_fill_borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_fill_borrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_fill_loan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_fill_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hits_fill_loan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hits_fill_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hits_fill_loan_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hits_fill_loan_ge

/-- info: 'Minerva.Verification.Issy.BorrowLoans.payloadOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.payloadOf

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_fill_borrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_fill_borrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_fill_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_fill_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_fill

/-- info: 'Minerva.Verification.Issy.BorrowLoans.inList' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.inList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.precedes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.precedes

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.selected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.selected

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.lookupParent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.lookupParent

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.parentOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.parentOf

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.rebuildStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.rebuildStep

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.table

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.endedBy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.endedBy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.tableAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.tableAt

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.state' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.state

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.rebuild' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.rebuild

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.entryOk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.entryOk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.check

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.EntryFacts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.EntryFacts

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.facts_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.facts_of_check

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.state_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.state_congr

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.ShallowAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.ShallowAt

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.Shallow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.Shallow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.shallowCheck' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.shallowCheck

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.shallow_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.shallow_of_check

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.childFirstFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.childFirstFrom

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.ChildFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.ChildFirst

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.table_eq_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.table_eq_fill

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.endBorrow_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.endBorrow_state

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_state' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_state

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_eq_rebuild_of_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_eq_rebuild_of_check

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.endBorrow_state_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.endBorrow_state_none

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_state_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_state_none

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_eq_none_of_parentFirst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.restore_eq_none_of_parentFirst

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Value.mapAtoms' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Value.mapAtoms

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Value.mapAtomsList' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Value.mapAtomsList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Context.mapAtoms' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Context.mapAtoms

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ForestCert.check_mapAtoms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ForestCert.check_mapAtoms

/-- info: 'Minerva.Verification.Issy.BorrowLoans.calledForest' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.calledForest

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_check_erased' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_check_erased

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_check

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_schedule

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_restore

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_parent_not_lineage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_parent_not_lineage

/-- info: 'Minerva.Verification.Issy.BorrowLoans.called_parent_first_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.called_parent_first_refused

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_putGet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_putGet

/-- info: 'Minerva.Verification.Issy.BorrowLoans.focus_hole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.focus_hole

/-- info: 'Minerva.Verification.Issy.BorrowLoans.access_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.access_ready

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_mutable_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_mutable_eq

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_endBorrow_getPut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_endBorrow_getPut

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nestedViews' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nestedViews

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nested_view_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nested_view_refused
