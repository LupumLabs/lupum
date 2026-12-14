import Minerva.Verification.Issy.BorrowLoanOrigin
import Minerva.Verification.Issy.BorrowLoansStep

/-! Exact finite-prefix observation of restored loans.

A witness is an origin and a payload. The profile `Profile` is fixed first, from the declarative
restoration law: an edge from `before` to `after` gives birth to `(o, v)` when, for some id `x`,
`RestoresAt x v before after` holds and `o` is the origin of `x` at that prefix (`Restored`).
`RestoresAt` is `RestoresOnce` with the restored value named. The observer `available` reads
only the admitted edges: an instruction edge emits nothing, and an edge `finish x` emits the
content of the one scanned borrow `x` of the source context with the origin of `x`. Transport is
the identity, because a witness holds no context data.

Results. No non-call instruction step is a restoration: each one changes the frame layout
(`step_not_restoresOnce`, Q92). A two-phase borrow can hide a loan in a shared payload, so the
scanned loan count can decrease (`reserved_borrow_hides_loan`); the step is still no
restoration. `RestoresNone calls` states the same for call steps; it is a hypothesis. Under it,
`available` and `Profile` agree on every history (`available_iff`). The proof reads
`endBorrow_restoresOnce` and two lemmas: the restored value is the scanned content
(`borrowContent_of_restoresAt`), and a successful `endBorrow y` restores only `y`
(`restoresAt_finish`). The depth bound 64 is not a premise of `available_iff`, because the
edges are interpreter edges. It enters when the profile is read on declarative restorations:
below the bound each one is an edge (`finish_of_restoresOnce`); above it the interpreter refuses
one (`deep_restoration_refused`). The recurrence is `available_snoc`, the edge law is
`profile_snoc`, and a refused edge adds nothing (`available_refused`).

One-shot (Q93). If an end removes the id from the context, later steps under `MintsAbove` and
`NextAbove` never end it again (`oneShot_of_gone`), and one origin is restored at most once on a
path (`restored_once_of_gone`). Without that premise the law fails on a reachable context: a
call that satisfies `MintsAbove` and `RestoresNone` copies a reserved pair, the copy survives the
first end, `activate` turns it into a new borrow and loan of the same id, and the same origin is
restored twice on one path (`twice_restored`). `available_iff` still holds there; set equality
does not see the repeated record.

Pins. A scan on a refused end finds a value that no restoration has (`scan_on_refusal_unsound`).
A repeated end is refused and adds nothing (`repeated_end`). Equal payloads of distinct loans
stay distinct witnesses (`equal_payloads_distinct`). A batch `restore` that fails in the middle
returns `none`, while single end edges keep the earlier witness (`batch_refusal_drops_prefix`).
A silent call that restores breaks completeness (`silent_call_breaks_completeness`).

Trusted: the mirror `BorrowLoans`, `MintsAbove calls` and `RestoresNone calls` where used. This
module imports `BorrowLoanOrigin` and `BorrowLoansStep` only.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

open BorrowOrigins (Instruction BorrowKind Place)

/-! ## Instruction edges are no restorations (Q92) -/

/-- A restoration keeps the frame layout. -/
theorem restoresOnce_shape {id : LoanId} {context next : Context A}
    (restores : RestoresOnce id context next) : shape next = shape context := by
  obtain ⟨_, _, _, _, _, _, ⟨first, _⟩, _, _, ⟨second, _⟩⟩ := restores
  exact second.trans first

/-- No step of `StorageLive`, `StorageDead` or a borrow is a restoration: each changes the frame
layout. -/
theorem step_not_restoresOnce (calls : Calls A) {instruction : Instruction}
    (nonCall : ∀ statement callee argument destination unwind,
      instruction ≠ .call statement callee argument destination unwind)
    {context next : Context A} (stepped : step calls instruction context = some next)
    (id : LoanId) : ¬ RestoresOnce id context next := by
  intro restores
  have same := restoresOnce_shape restores
  cases instruction with
  | live statement index =>
      simp only [step] at stepped
      split at stepped
      · simp at stepped
      · simp only [Option.some.injEq] at stepped
        subst stepped
        have length := congrArg (fun layout => layout.1.length) same
        simp [shape] at length
  | dead statement index =>
      simp only [step, storageDead, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
      obtain ⟨⟨value, locals⟩, -, rest⟩ := stepped
      have count : next.dummies.length = context.dummies.length + 1 := by
        split at rest <;> simp only [Option.pure_def, Option.some.injEq, reduceCtorEq] at rest
        all_goals (subst rest; simp)
      have length := congrArg (fun layout => layout.2.2.1) same
      simp only [shape] at length
      omega
  | borrow statement destination kind place =>
      have advanced := borrow_next destination kind place context next stepped
      have length := congrArg (fun layout => layout.2.2.2.2) same
      simp only [shape] at length
      omega
  | call statement callee argument destination unwind =>
      exact nonCall statement callee argument destination unwind rfl
  | ret _ => simp [step] at stepped
  | unwind _ => simp [step] at stepped

/-- No call step is a restoration. The interpreter does not prove it; a caller states it. -/
def RestoresNone (calls : Calls A) : Prop :=
  ∀ statement callee argument destination unwind (context next : Context A) (id : LoanId),
    step calls (.call statement callee argument destination unwind) context = some next →
      ¬ RestoresOnce id context next

/-- Under `RestoresNone`, no instruction edge is a restoration. -/
theorem instr_not_restoresOnce {calls : Calls A} (silent : RestoresNone calls)
    {instruction : Instruction} {context next : Context A}
    (stepped : step calls instruction context = some next) (id : LoanId) :
    ¬ RestoresOnce id context next := by
  cases instruction with
  | call statement callee argument destination unwind =>
      exact silent statement callee argument destination unwind context next id stepped
  | _ => exact step_not_restoresOnce calls (by intros; simp) stepped id

/-! ## The restored value -/

/-- `RestoresOnce` with the restored value named. -/
def RestoresAt (id : LoanId) (restored : Value A) (context next : Context A) : Prop :=
  ∃ (borrowHole loanHole : Hole A) (middle : Context A),
    borrowHole.Within false ∧
    hitsList false (isBorrow id) (values context) = 1 ∧
    Replaces context middle (borrowHole.plug (.mutable id restored)) (borrowHole.plug .bottom) ∧
    Clean restored ∧
    hitsList true (isLoan id) (values middle) = 1 ∧
    Replaces middle next (loanHole.plug (.loan id)) (loanHole.plug restored)

/-- `RestoresOnce` is `RestoresAt` for some restored value. -/
theorem restoresOnce_iff {id : LoanId} {context next : Context A} :
    RestoresOnce id context next ↔ ∃ restored, RestoresAt id restored context next :=
  Iff.rfl

mutual
/-- The content of the first borrow `id` in the region of the first `endBorrow` scan: record
fields, no borrow contents, no shared payloads. -/
def borrowContent (id : LoanId) : Value A → Option (Value A)
  | .record _ fields => borrowContentList id fields
  | .mutable found child => if found = id then some child else none
  | _ => none

/-- The content of the first borrow `id` in a list of values. -/
def borrowContentList (id : LoanId) : List (Value A) → Option (Value A)
  | [] => none
  | value :: rest => (borrowContent id value).or (borrowContentList id rest)
end

mutual
private theorem borrowContent_of_zero {id : LoanId} :
    ∀ {value : Value A}, hits false (isBorrow id) value = 0 → borrowContent id value = none
  | .record _ fields, zero => by
      simp only [hits, isBorrow, Bool.false_eq_true, ↓reduceIte] at zero
      simp only [borrowContent]
      exact borrowContentList_of_zero zero
  | .mutable found child, zero => by
      by_cases same : found = id
      · simp [hits, isBorrow, same] at zero
      · simp [borrowContent, same]
  | .bottom, _ | .atom _, _ | .reserved _, _ | .loan _, _ | .shared _ _, _ => rfl

private theorem borrowContentList_of_zero {id : LoanId} :
    ∀ {values : List (Value A)}, hitsList false (isBorrow id) values = 0 →
      borrowContentList id values = none
  | [], _ => rfl
  | value :: rest, zero => by
      simp only [hitsList] at zero
      simp only [borrowContentList,
        borrowContent_of_zero (by omega : hits false (isBorrow id) value = 0),
        borrowContentList_of_zero (by omega : hitsList false (isBorrow id) rest = 0)]
      rfl
end

private theorem borrowContentList_append (id : LoanId) :
    ∀ first second : List (Value A),
      borrowContentList id (first ++ second) =
        (borrowContentList id first).or (borrowContentList id second)
  | [], _ => by simp [borrowContentList]
  | value :: rest, second => by
      simp [borrowContentList, borrowContentList_append id rest second, Option.or_assoc]

private theorem borrowContent_plug (id : LoanId) (restored : Value A) :
    ∀ hole : Hole A, hole.Within false → hole.beside false (isBorrow id) = 0 →
      borrowContent id (hole.plug (.mutable id restored)) = some restored
  | .here, _, _ => by simp [Hole.plug, borrowContent]
  | .field _ before hole after, within, beside => by
      simp only [Hole.beside] at beside
      simp only [Hole.plug, borrowContent, borrowContentList_append, borrowContentList,
        borrowContentList_of_zero (by omega : hitsList false (isBorrow id) before = 0),
        borrowContent_plug id restored hole within (by omega), Option.none_or, Option.some_or]
  | .content _ _, within, _ => by simp [Hole.Within] at within

/-- The restored value of a restoration is the scanned borrow content. -/
theorem borrowContent_of_restoresAt {id : LoanId} {restored : Value A} {context next : Context A}
    (restores : RestoresAt id restored context next) :
    borrowContentList id (values context) = some restored := by
  obtain ⟨hole, _, _, within, count, ⟨_, pre, post, split, _⟩, _⟩ := restores
  have plugged := hits_plug (borrow_framesMiss id) (.mutable id restored : Value A) hole within
  have self : hits false (isBorrow id) (.mutable id restored : Value A) = 1 := by
    simp [hits, isBorrow]
  rw [split, hitsList_append, hitsList, plugged, self] at count
  rw [split, borrowContentList_append, borrowContentList,
    borrowContentList_of_zero (by omega : hitsList false (isBorrow id) pre = 0),
    borrowContent_plug id restored hole within (by omega)]
  simp

/-- A restoration names one restored value. -/
theorem restoresAt_unique {id : LoanId} {first second : Value A} {context next next' : Context A}
    (left : RestoresAt id first context next) (right : RestoresAt id second context next') :
    first = second :=
  Option.some.inj ((borrowContent_of_restoresAt left).symm.trans
    (borrowContent_of_restoresAt right))

/-- A successful `endBorrow` restores the scanned content. -/
theorem endBorrow_restoresAt {id : LoanId} {context next : Context A}
    (ended : endBorrow id context = some next) :
    ∃ restored, borrowContentList id (values context) = some restored ∧
      RestoresAt id restored context next := by
  obtain ⟨restored, restores⟩ := restoresOnce_iff.mp (endBorrow_restoresOnce ended)
  exact ⟨restored, borrowContent_of_restoresAt restores, restores⟩

/-- A successful `endBorrow y` restores only `y`: another restoration would keep a `loan y`. -/
theorem restoresAt_finish {x y : LoanId} {restored : Value A} {context next : Context A}
    (ended : endBorrow y context = some next) (restores : RestoresAt x restored context next) :
    x = y := by
  refine Classical.byContradiction fun different => ?_
  have gone := endBorrow_no_loan ended
  have present : hitsList true (isLoan y) (values context) ≠ 0 := fun zero => by
    rw [endBorrow_eq_none_of_no_loan zero] at ended
    exact absurd ended (by simp)
  obtain ⟨hole, hole', middle, -, -, ⟨-, pre, post, split, entries⟩, clean, -,
    ⟨-, pre', post', split', entries'⟩⟩ := restores
  have plugBorrow := hits_plug (loan_framesMiss y) (.mutable x restored : Value A) hole
    hole.within_true
  have plugBottom := hits_plug (loan_framesMiss y) (.bottom : Value A) hole hole.within_true
  have plugLoan := hits_plug (loan_framesMiss y) (.loan x : Value A) hole' hole'.within_true
  have plugRestored := hits_plug (loan_framesMiss y) restored hole' hole'.within_true
  have restoredZero := hits_loan_of_clean (id := y) clean
  have borrowZero : hits true (isLoan y) (.mutable x restored : Value A) = 0 := by
    simp [hits, isLoan, restoredZero]
  have bottomZero : hits true (isLoan y) (.bottom : Value A) = 0 := by simp [hits, isLoan]
  have loanZero : hits true (isLoan y) (.loan x : Value A) = 0 := by
    simp [hits, isLoan, different]
  have first := congrArg (hitsList true (isLoan y)) entries
  have second := congrArg (hitsList true (isLoan y)) split'
  rw [split, hitsList_append, hitsList] at present
  rw [entries', hitsList_append, hitsList] at gone
  rw [hitsList_append, hitsList] at first second
  omega

/-! ## Profile and observer -/

/-- A witness: origin data and a payload. -/
abbrev Witness (A : Type) := (List Edge × Nat) × Value A

/-- The birth predicate of an edge, from `RestoresAt`: some id `x` is restored with the
payload, and the witness origin is the origin of `x` at the prefix `done`. -/
def Restored (calls : Calls A) (root : Context A) (done : List Edge) (before after : Context A)
    (witness : Witness A) : Prop :=
  ∃ x, RestoresAt x witness.2 before after ∧ originOf calls root done x = some witness.1

/-- The births along `rest` from `before`, after the prefix `done`. -/
def births (calls : Calls A) (root : Context A) :
    List Edge → Context A → List Edge → Witness A → Prop
  | _, _, [], _ => False
  | done, before, edge :: rest, witness =>
      match edge.apply calls before with
      | none => False
      | some after =>
          Restored calls root done before after witness ∨
            births calls root (done ++ [edge]) after rest witness

/-- The profile: the start witnesses and the births along the history. -/
def Profile (calls : Calls A) (root : Context A) (initial : List (Witness A))
    (history : List Edge) (witness : Witness A) : Prop :=
  witness ∈ initial ∨ births calls root [] root history witness

/-- What the observer reads from one admitted edge. -/
def emitted (calls : Calls A) (root : Context A) (done : List Edge) (before : Context A) :
    Edge → List (Witness A)
  | .instr _ => []
  | .finish id =>
      match borrowContentList id (values before), originOf calls root done id with
      | some restored, some origin => [(origin, restored)]
      | _, _ => []

/-- The emissions along `rest` from `before`, after the prefix `done`. -/
def emissions (calls : Calls A) (root : Context A) :
    List Edge → Context A → List Edge → List (Witness A)
  | _, _, [] => []
  | done, before, edge :: rest =>
      match edge.apply calls before with
      | none => []
      | some after =>
          emitted calls root done before edge ++ emissions calls root (done ++ [edge]) after rest

/-- The observer: the start witnesses and the emissions along the history. -/
def available (calls : Calls A) (root : Context A) (initial : List (Witness A))
    (history : List Edge) : List (Witness A) :=
  initial ++ emissions calls root [] root history

/-- The one-edge law: under `RestoresNone`, an admitted edge emits exactly its births. -/
theorem emitted_iff {calls : Calls A} (silent : RestoresNone calls) {root : Context A}
    {done : List Edge} {before after : Context A} {edge : Edge}
    (applied : edge.apply calls before = some after) (witness : Witness A) :
    witness ∈ emitted calls root done before edge ↔
      Restored calls root done before after witness := by
  cases edge with
  | instr instruction =>
      simp only [emitted, List.not_mem_nil, false_iff]
      rintro ⟨x, restores, -⟩
      exact instr_not_restoresOnce silent applied x (restoresOnce_iff.mpr ⟨_, restores⟩)
  | finish id =>
      simp only [Edge.apply] at applied
      obtain ⟨restored, scanned, restores⟩ := endBorrow_restoresAt applied
      constructor
      · intro member
        simp only [emitted, scanned] at member
        cases origin : originOf calls root done id with
        | none => simp [origin] at member
        | some found =>
            simp only [origin, List.mem_singleton] at member
            subst member
            exact ⟨id, restores, origin⟩
      · rintro ⟨x, restoresX, origin⟩
        have same := restoresAt_finish applied restoresX
        subst same
        have payload := restoresAt_unique restoresX restores
        simp only [emitted, scanned, origin, List.mem_singleton]
        rw [← payload]

private theorem emissions_iff {calls : Calls A} (silent : RestoresNone calls) (root : Context A)
    (witness : Witness A) : ∀ (rest done : List Edge) (before : Context A),
      witness ∈ emissions calls root done before rest ↔
        births calls root done before rest witness
  | [], _, _ => by simp [emissions, births]
  | edge :: rest, done, before => by
      simp only [emissions, births]
      cases applied : edge.apply calls before with
      | none => simp
      | some after =>
          simp only [List.mem_append, emitted_iff silent applied,
            emissions_iff silent root witness rest (done ++ [edge]) after]

/-- Exact finite-prefix observation: under `RestoresNone`, the observer holds exactly the
profile on every history. No depth bound is a premise. -/
theorem available_iff {calls : Calls A} (silent : RestoresNone calls) (root : Context A)
    (initial : List (Witness A)) (history : List Edge) (witness : Witness A) :
    witness ∈ available calls root initial history ↔
      Profile calls root initial history witness := by
  simp only [available, Profile, List.mem_append, emissions_iff silent root witness]

private theorem emissions_append (calls : Calls A) (root : Context A) :
    ∀ (first second done : List Edge) (before : Context A),
      emissions calls root done before (first ++ second) =
        match walk calls before first with
        | none => emissions calls root done before first
        | some middle =>
            emissions calls root done before first ++
              emissions calls root (done ++ first) middle second
  | [], second, done, before => by simp [walk, emissions]
  | edge :: rest, second, done, before => by
      simp only [List.cons_append, emissions, walk]
      cases edge.apply calls before with
      | none => rfl
      | some after =>
          simp only [Option.bind_some]
          rw [emissions_append calls root rest second (done ++ [edge]) after]
          cases walk calls after rest with
          | none => rfl
          | some middle => simp

private theorem births_append (calls : Calls A) (root : Context A) (witness : Witness A) :
    ∀ (first second done : List Edge) (before : Context A),
      births calls root done before (first ++ second) witness ↔
        match walk calls before first with
        | none => births calls root done before first witness
        | some middle =>
            births calls root done before first witness ∨
              births calls root (done ++ first) middle second witness
  | [], second, done, before => by simp [walk, births]
  | edge :: rest, second, done, before => by
      simp only [List.cons_append, births, walk]
      cases edge.apply calls before with
      | none => simp
      | some after =>
          simp only [Option.bind_some]
          rw [births_append calls root witness rest second (done ++ [edge]) after]
          cases walk calls after rest with
          | none => simp
          | some middle => simp [or_assoc]

/-- The observer recurrence: an admitted edge appends its emission to the transported state. -/
theorem available_snoc (calls : Calls A) (root : Context A) (initial : List (Witness A))
    {history : List Edge} {context after : Context A} {edge : Edge}
    (reached : walk calls root history = some context)
    (applied : edge.apply calls context = some after) :
    available calls root initial (history ++ [edge]) =
      available calls root initial history ++ emitted calls root history context edge := by
  simp [available, emissions_append, reached, emissions, applied]

/-- A refused edge adds nothing. -/
theorem available_refused (calls : Calls A) (root : Context A) (initial : List (Witness A))
    {history : List Edge} {context : Context A} {edge : Edge}
    (reached : walk calls root history = some context)
    (refused : edge.apply calls context = none) :
    available calls root initial (history ++ [edge]) = available calls root initial history := by
  simp [available, emissions_append, reached, emissions, refused]

/-- The profile edge law (A1): an admitted edge adds its births. -/
theorem profile_snoc (calls : Calls A) (root : Context A) (initial : List (Witness A))
    {history : List Edge} {context after : Context A} {edge : Edge}
    (reached : walk calls root history = some context)
    (applied : edge.apply calls context = some after) (witness : Witness A) :
    Profile calls root initial (history ++ [edge]) witness ↔
      Profile calls root initial history witness ∨
        Restored calls root history context after witness := by
  simp [Profile, births_append, reached, births, applied, or_assoc]

/-- Below the scan bound, every declarative restoration is an admitted `finish` edge. -/
theorem finish_of_restoresOnce (calls : Calls A) {id : LoanId} {context next : Context A}
    (shallow : ∀ value ∈ values context, depth value < 64)
    (restores : RestoresOnce id context next) :
    (Edge.finish id).apply calls context = some next :=
  endBorrow_of_restoresOnce shallow restores

/-! ## One-shot restoration (Q93) -/

private theorem mem_ids_plug (x : LoanId) (content : Value A) :
    ∀ hole : Hole A, x ∈ ids (hole.plug (.mutable x content))
  | .here => by simp [Hole.plug, ids]
  | .field _ before hole after => by
      simp only [Hole.plug, ids]
      exact mem_idsList.mpr ⟨_, by simp, mem_ids_plug x content hole⟩
  | .content _ hole => by
      simp only [Hole.plug, ids]
      exact List.mem_cons_of_mem _ (mem_ids_plug x content hole)

/-- A context that admits `endBorrow x` holds `x`. -/
theorem held_of_endBorrow {x : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) : x ∈ contextIds context := by
  obtain ⟨restored, restores⟩ := restoresOnce_iff.mp (endBorrow_restoresOnce ended)
  obtain ⟨hole, _, _, _, _, ⟨_, pre, post, split, _⟩, _⟩ := restores
  exact mem_contextIds.mpr ⟨hole.plug (.mutable x restored), by rw [split]; simp,
    mem_ids_plug x restored hole⟩

private theorem gone_walk {calls : Calls A} (oracle : MintsAbove calls) (x : LoanId) :
    ∀ (rest : List Edge) (context last : Context A), x ∉ contextIds context →
      x.index < context.next → walk calls context rest = some last → x ∉ contextIds last
  | [], context, last, absent, _, walked => by
      simp only [walk, Option.some.injEq] at walked
      exact walked ▸ absent
  | edge :: rest, context, last, absent, below, walked => by
      simp only [walk, Option.bind_eq_some_iff] at walked
      obtain ⟨after, applied, walked⟩ := walked
      obtain ⟨grows, added⟩ := apply_ids calls oracle applied
      refine gone_walk oracle x rest after last (fun held => ?_) (by omega) walked
      rcases added x held with old | ⟨low, -⟩
      · exact absent old
      · omega

/-- One-shot law: under `MintsAbove` and `NextAbove root`, if an end of `x` removes `x` from the
context, every later end of `x` on the path is refused. -/
theorem oneShot_of_gone {calls : Calls A} (oracle : MintsAbove calls) {root : Context A}
    (above : NextAbove root) {history later : List Edge} {context ended last : Context A}
    {x : LoanId} (reached : walk calls root history = some context)
    (restored : endBorrow x context = some ended) (gone : x ∉ contextIds ended)
    (walked : walk calls ended later = some last) : endBorrow x last = none := by
  have below := (nextAbove_walk calls oracle history root context above reached).1 x
    (held_of_endBorrow restored)
  rw [← (endBorrow_ids restored).2] at below
  have absent := gone_walk oracle x later ended last gone below walked
  cases again : endBorrow x last with
  | none => rfl
  | some _ => exact absurd (held_of_endBorrow again) absent

/-- Ledger law: under the premises of `oneShot_of_gone`, two end edges on one path never
restore one origin. -/
theorem restored_once_of_gone {calls : Calls A} (oracle : MintsAbove calls) {root : Context A}
    (above : NextAbove root) {history later : List Edge} {context ended last : Context A}
    {x y : LoanId} {found : List Edge × Nat} (reached : walk calls root history = some context)
    (restored : endBorrow x context = some ended) (gone : x ∉ contextIds ended)
    (walked : walk calls ended later = some last)
    (first : originOf calls root history x = some found)
    (second : originOf calls root (history ++ [.finish x] ++ later) y = some found) :
    endBorrow y last = none := by
  have same := originOf_injective first second
  subst same
  exact oneShot_of_gone oracle above reached restored gone walked

/-! ## Pins -/

/-- A two-phase borrow of a record that holds `loan ⟨5⟩`. -/
def hideCell : Context Nat :=
  { locals := [(1, .record 0 [.loan ⟨5⟩]), (2, .bottom)], callers := [], dummies := [],
    roots := [], next := 6 }

/-- Q92, literal form: a two-phase borrow moves a loan into a shared payload, so the scanned
loan count decreases; the step is still no restoration. -/
theorem reserved_borrow_hides_loan :
    ∃ next, step refuseCalls (.borrow 0 2 .reserved (.local 1)) hideCell = some next ∧
      hitsList true (isLoan ⟨5⟩) (values hideCell) = 1 ∧
      hitsList true (isLoan ⟨5⟩) (values next) = 0 ∧
      ¬ RestoresOnce ⟨5⟩ hideCell next := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  exact step_not_restoresOnce refuseCalls (instruction := .borrow 0 2 .reserved (.local 1))
    (fun _ _ _ _ _ same => by cases same) rfl ⟨5⟩

/-- A borrow whose content is `bottom`. -/
def bottomCell : Context Nat :=
  { locals := [(1, .mutable ⟨0⟩ .bottom)], callers := [], dummies := [],
    roots := [.loan ⟨0⟩], next := 1 }

/-- The end is refused, the scan still finds a content, and no restoration has it. An observer
that emits on refusal adds a witness outside the profile. -/
theorem scan_on_refusal_unsound :
    endBorrow ⟨0⟩ bottomCell = none ∧
      borrowContentList ⟨0⟩ (values bottomCell) = some .bottom ∧
      ∀ restored next, ¬ RestoresAt ⟨0⟩ restored bottomCell next := by
  refine ⟨rfl, rfl, fun restored next restores => ?_⟩
  have scanned := borrowContent_of_restoresAt restores
  have same : Value.bottom = restored := Option.some.inj (by rw [← scanned]; rfl)
  obtain ⟨_, _, _, _, _, _, clean, _⟩ := restores
  subst same
  exact absurd clean.2 (by decide)

/-- Two ends of one loan: the second is refused and adds nothing. -/
theorem repeated_end :
    walk refuseCalls (lentCell 7) [.finish ⟨0⟩, .finish ⟨0⟩] = none ∧
      available refuseCalls (lentCell 7) [] ([.finish ⟨0⟩] ++ [.finish ⟨0⟩]) =
        available refuseCalls (lentCell 7) [] [.finish ⟨0⟩] ∧
      available refuseCalls (lentCell 7) [] [.finish ⟨0⟩] = [(([], 0), .atom 7)] :=
  ⟨rfl, available_refused refuseCalls _ [] (context := restoredCell 7) rfl rfl, rfl⟩

/-- Two locals with the payload `1`. -/
def twinRoot : Context Nat :=
  { locals := [(1, .atom 1), (2, .atom 1), (3, .bottom), (4, .bottom)], callers := [],
    dummies := [], roots := [], next := 0 }

/-- Borrow local 1 into local 3. -/
def twinFirst : Edge := .instr (.borrow 0 3 .mutable (.local 1))

/-- Borrow local 2 into local 4. -/
def twinSecond : Edge := .instr (.borrow 0 4 .mutable (.local 2))

/-- Equal payloads of distinct loans give two witnesses with distinct origins. -/
theorem equal_payloads_distinct :
    available refuseCalls twinRoot [] [twinFirst, twinSecond, .finish ⟨0⟩, .finish ⟨1⟩] =
      [(([twinFirst], 0), .atom 1), (([twinFirst, twinSecond], 0), .atom 1)] ∧
      ([twinFirst], 0) ≠ ([twinFirst, twinSecond], 0) :=
  ⟨rfl, by simp⟩

/-- A batch `restore` that repeats `⟨0⟩` returns `none` and no partial context; the single
edge keeps the first witness. -/
theorem batch_refusal_drops_prefix :
    (walk refuseCalls twinRoot [twinFirst, twinSecond]).bind (restore [⟨0⟩, ⟨0⟩]) = none ∧
      available refuseCalls twinRoot [] [twinFirst, twinSecond, .finish ⟨0⟩] =
        [(([twinFirst], 0), .atom 1)] :=
  ⟨rfl, rfl⟩

/-- A lent cell with a spare argument and a dummy. -/
def silentRoot : Context Nat :=
  { locals := [(1, .mutable ⟨0⟩ (.atom 7)), (2, .atom 3), (3, .bottom)], callers := [],
    dummies := [.bottom], roots := [.loan ⟨0⟩], next := 1 }

/-- The callee result context: the cell restored. -/
def silentOut : Context Nat :=
  { locals := [(1, .bottom), (2, .atom 3), (3, .bottom)], callers := [], dummies := [],
    roots := [.atom 7], next := 1 }

/-- A call oracle that restores the cell and reports nothing. -/
def silentCalls : Calls Nat := fun _ input =>
  if input.next = 1 then some (.bottom, silentOut) else none

/-- The call edge. -/
def silentEdge : Edge := .instr (.call 0 0 2 3 [])

/-- A silent call restores: `RestoresNone` fails, and the profile has a witness that the observer
lacks, while `MintsAbove` and `NextAbove` hold. -/
theorem silent_call_breaks_completeness :
    MintsAbove silentCalls ∧ NextAbove silentRoot ∧ ¬ RestoresNone silentCalls ∧
      Profile silentCalls silentRoot [] [silentEdge] (([], 0), .atom 7) ∧
      (([], 0), .atom 7) ∉ available silentCalls silentRoot [] [silentEdge] := by
  have ended : endBorrow ⟨0⟩ silentRoot =
      step silentCalls (.call 0 0 2 3 []) silentRoot := rfl
  obtain ⟨restored, scanned, restores⟩ := endBorrow_restoresAt ended
  have same : restored = .atom 7 := Option.some.inj (by rw [← scanned]; rfl)
  subst same
  refine ⟨?_, ?_, fun silent => silent 0 0 2 3 [] silentRoot _ ⟨0⟩ ended.symm
    (restoresOnce_iff.mpr ⟨_, restores⟩), Or.inr ?_, ?_⟩
  · intro _ input result output called
    simp only [silentCalls] at called
    split at called
    · rename_i next
      simp only [Option.some.injEq, Prod.mk.injEq] at called
      obtain ⟨rfl, rfl⟩ := called
      refine ⟨by simp [next, silentOut], fun x member => ?_⟩
      simp [silentOut, contextIds, values, idsList, ids] at member
    · simp at called
  · intro x member
    simp [contextIds, silentRoot, values, idsList, ids] at member
    subst member
    decide
  · simp only [births, silentEdge, Edge.apply, ← ended]
    exact Or.inl ⟨⟨0⟩, restores, rfl⟩
  · have empty : available silentCalls silentRoot [] [silentEdge] = [] := rfl
    simp [empty]

/-- A start context with one atom to lend and one call argument; no loan. -/
def dupRoot : Context Nat :=
  { locals := [(1, .atom 5), (2, .bottom), (3, .bottom), (4, .atom 9)], callers := [],
    dummies := [], roots := [], next := 0 }

/-- The callee result context: the reserved pair of `⟨0⟩` and a new active pair of `⟨0⟩`. -/
def dupOut : Context Nat :=
  { locals := [(1, .shared ⟨0⟩ (.atom 5)), (2, .reserved ⟨0⟩),
      (3, .mutable ⟨0⟩ (.atom 7)), (4, .bottom)], callers := [], dummies := [.bottom],
    roots := [.loan ⟨0⟩], next := 1 }

/-- A call oracle that copies the id `⟨0⟩` of its input into a new active pair. It runs only
on inputs with no root, the id `⟨0⟩` and `next = 1`. -/
def dupCalls : Calls Nat := fun _ input =>
  if input.roots.length = 0 ∧ holds ⟨0⟩ (contextIds input) = true ∧ input.next = 1 then
    some (.bottom, dupOut)
  else none

/-- Reserve local 1 into local 2. -/
def dupReserve : Edge := .instr (.borrow 0 2 .reserved (.local 1))

/-- The path: reserve, call, end `⟨0⟩`, reborrow through the reservation (this activates it),
end `⟨1⟩`, end `⟨0⟩` again. -/
def dupPath : List Edge :=
  [dupReserve, .instr (.call 0 0 4 4 []), .finish ⟨0⟩,
    .instr (.borrow 0 3 .mutable (.deref (.local 2))), .finish ⟨1⟩, .finish ⟨0⟩]

private theorem assign_roots {destination : Nat} {value : Value A} {context next : Context A}
    (assigned : assign destination value context = some next) : next.roots = context.roots := by
  unfold assign at assigned
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at assigned
  obtain ⟨old, -, rest⟩ := assigned
  split at rest
  · simp at rest
  · simp at rest
  · simp only [Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at rest
    obtain ⟨_, -, rfl⟩ := rest
    rfl

/-- Q93: under `MintsAbove`, `RestoresNone` and `NextAbove`, one path restores the origin
`([dupReserve], 0)` twice. The first end leaves the copied reserved pair, and the reborrow
activates it. -/
theorem twice_restored :
    MintsAbove dupCalls ∧ RestoresNone dupCalls ∧ NextAbove dupRoot ∧
      (walk dupCalls dupRoot dupPath).isSome ∧
      available dupCalls dupRoot [] dupPath =
        [(([dupReserve], 0), .atom 7), ((dupPath.take 4, 0), .atom 5),
          (([dupReserve], 0), .atom 5)] := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro _ input result output called
    simp only [dupCalls] at called
    split at called
    · rename_i fired
      simp only [Option.some.injEq, Prod.mk.injEq] at called
      obtain ⟨rfl, rfl⟩ := called
      refine ⟨by simp [fired.2.2, dupOut], fun x member => Or.inl ?_⟩
      have zero : x = ⟨0⟩ := by
        simp [dupOut, contextIds, values, idsList, ids] at member
        exact member
      exact zero ▸ holds_iff.mp fired.2.1
    · simp at called
  · intro statement callee argument destination unwind context next id stepped restores
    have same := restoresOnce_shape restores
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
    obtain ⟨value, -, rest⟩ := stepped
    simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at rest
    obtain ⟨-, locals, -, ⟨result, output⟩, called, assigned⟩ := rest
    simp only [dupCalls] at called
    split at called
    · rename_i fired
      simp only [Option.some.injEq, Prod.mk.injEq] at called
      obtain ⟨rfl, rfl⟩ := called
      have roots := assign_roots assigned
      have length := congrArg (fun layout => layout.2.2.2.1) same
      simp only [shape, roots, dupOut, List.length_cons, List.length_nil] at length
      have none := fired.1
      omega
    · simp at called
  · intro x member
    simp [contextIds, dupRoot, values, idsList, ids] at member

/-- The value under `depth` single-field records. -/
def nest : Nat → Value Nat → Value Nat
  | 0, value => value
  | depth + 1, value => .record 0 [nest depth value]

/-- The hole of `nest`. -/
def nestHole : Nat → Hole Nat
  | 0 => .here
  | depth + 1 => .field 0 [] (nestHole depth) []

private theorem nestHole_plug : ∀ (depth : Nat) (value : Value Nat),
    (nestHole depth).plug value = nest depth value
  | 0, _ => rfl
  | depth + 1, value => by simp [nestHole, nest, Hole.plug, nestHole_plug depth value]

private theorem nestHole_within : ∀ (depth : Nat) (enter : Bool), (nestHole depth).Within enter
  | 0, _ => trivial
  | depth + 1, enter => nestHole_within depth enter

/-- A borrow under 64 records, lent to a root. -/
def deepCell : Context Nat :=
  { locals := [(1, nest 64 (.mutable ⟨0⟩ (.atom 7)))], callers := [], dummies := [],
    roots := [.loan ⟨0⟩], next := 1 }

/-- The deep cell after a restoration. -/
def deepRestored : Context Nat :=
  { locals := [(1, nest 64 .bottom)], callers := [], dummies := [], roots := [.atom 7],
    next := 1 }

set_option maxRecDepth 8000 in
/-- At depth 64 a declarative restoration exists and the interpreter refuses it. -/
theorem deep_restoration_refused :
    RestoresOnce ⟨0⟩ deepCell deepRestored ∧ endBorrow ⟨0⟩ deepCell = none := by
  refine ⟨⟨.atom 7, nestHole 64, .here, { deepCell with locals := [(1, nest 64 .bottom)] },
    nestHole_within 64 false, rfl, ⟨rfl, [], [.loan ⟨0⟩], ?_, ?_⟩, ⟨rfl, rfl⟩, rfl,
    ⟨rfl, [nest 64 .bottom], [], rfl, rfl⟩⟩, rfl⟩
  · rw [nestHole_plug]; rfl
  · rw [nestHole_plug]; rfl

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoresOnce_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoresOnce_shape

/-- info: 'Minerva.Verification.Issy.BorrowLoans.step_not_restoresOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.step_not_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.RestoresNone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.RestoresNone

/-- info: 'Minerva.Verification.Issy.BorrowLoans.instr_not_restoresOnce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.instr_not_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.RestoresAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.RestoresAt

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoresOnce_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoresOnce_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowContent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowContent

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowContentList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowContentList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowContent_of_restoresAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowContent_of_restoresAt

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoresAt_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoresAt_unique

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_restoresAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_restoresAt

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoresAt_finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoresAt_finish

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Witness' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Witness

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Restored' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Restored

/-- info: 'Minerva.Verification.Issy.BorrowLoans.births' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.births

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Profile' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Profile

/-- info: 'Minerva.Verification.Issy.BorrowLoans.emitted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.emitted

/-- info: 'Minerva.Verification.Issy.BorrowLoans.emissions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.emissions

/-- info: 'Minerva.Verification.Issy.BorrowLoans.available' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.available

/-- info: 'Minerva.Verification.Issy.BorrowLoans.emitted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.emitted_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.available_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.available_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.available_snoc

/-- info: 'Minerva.Verification.Issy.BorrowLoans.available_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.available_refused

/-- info: 'Minerva.Verification.Issy.BorrowLoans.profile_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.profile_snoc

/-- info: 'Minerva.Verification.Issy.BorrowLoans.finish_of_restoresOnce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.finish_of_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.held_of_endBorrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.held_of_endBorrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.oneShot_of_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.oneShot_of_gone

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restored_once_of_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restored_once_of_gone

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hideCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hideCell

/-- info: 'Minerva.Verification.Issy.BorrowLoans.reserved_borrow_hides_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.reserved_borrow_hides_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.bottomCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.bottomCell

/-- info: 'Minerva.Verification.Issy.BorrowLoans.scan_on_refusal_unsound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.scan_on_refusal_unsound

/-- info: 'Minerva.Verification.Issy.BorrowLoans.repeated_end' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.repeated_end

/-- info: 'Minerva.Verification.Issy.BorrowLoans.twinRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.twinRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.twinFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.twinFirst

/-- info: 'Minerva.Verification.Issy.BorrowLoans.twinSecond' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.twinSecond

/-- info: 'Minerva.Verification.Issy.BorrowLoans.equal_payloads_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.equal_payloads_distinct

/-- info: 'Minerva.Verification.Issy.BorrowLoans.batch_refusal_drops_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.batch_refusal_drops_prefix

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentOut

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentEdge

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silent_call_breaks_completeness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silent_call_breaks_completeness

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupOut

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupReserve' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupReserve

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupPath' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupPath

/-- info: 'Minerva.Verification.Issy.BorrowLoans.twice_restored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.twice_restored

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nest' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nest

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nestHole' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nestHole

/-- info: 'Minerva.Verification.Issy.BorrowLoans.deepCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.deepCell

/-- info: 'Minerva.Verification.Issy.BorrowLoans.deepRestored' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.deepRestored

/-- info: 'Minerva.Verification.Issy.BorrowLoans.deep_restoration_refused' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.deep_restoration_refused
