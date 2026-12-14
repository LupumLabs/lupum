import Minerva.Verification.Issy.BorrowLoanObservation
import Minerva.Verification.Issy.BorrowLoansForest

/-! The one-shot ledger of restored loans.

`twice_restored` of `BorrowLoanObservation` restores one origin twice on one path. Its call
oracle puts an existing id into a second active pair; `MintsAbove` permits that. This module
states the missing call law and proves the one-shot law under it.

The invariant. A holder is a node that carries an id: `loan`, `mutable`, `shared` or
`reserved`. `tally` counts the holders of one kind and id in a value list, at every depth.
`PairUnique` states that for every id the counts `(loan, mutable, shared, reserved)` are
`(0, 0, 0, 0)`, `(1, 1, 0, 0)` or `(0, 0, 1, 1)`: no holder, one active pair, or one two-phase
pair. It quantifies over all ids, but only held ids matter, so `pairUniqueB` decides it
(`pairUniqueB_iff`).

Preservation. `StorageLive` adds `bottom`; `StorageDead` permutes the values; a borrow adds one
pair of the fresh id (after the activations of its access); `activate` turns the two-phase pair
of one id into its active pair; `endBorrow x` removes the active pair of `x`. So every non-call
step and every `endBorrow` keep `PairUnique` (`pairUnique_step`, `pairUnique_endBorrow`). No
non-call instruction breaks it. A call keeps it under `NoCopy calls`: the oracle maps every
input with the invariant to a result and output with the invariant
(`pairUnique_call`). This is the step obligation itself, stated on the oracle. Along a walk
(`pairUnique_walk`) and a run (`pairUnique_run`) the invariant holds.

The ledger. Under `PairUnique`, a successful `endBorrow x` removes `x`
(`endBorrow_removes`), so the premise of `oneShot_of_gone` holds and one origin is restored at
most once on a path (`restored_once`). With `KeepsIds calls` (a call drops no id) the minted
origins split at every prefix into outstanding and restored ones, disjointly, and the ledger
has no repeated origin (`ledger_partition`). The observer then holds each restoration
occurrence exactly once (`occurrence_exact`).

Pins. `dupCalls` violates `NoCopy` (`dupCalls_not_noCopy`); with `twice_restored`, `NoCopy` is
independent of `MintsAbove` and `RestoresNone`. `rewindCalls` satisfies `NoCopy` and fails
`MintsAbove`; `silentCalls` satisfies `NoCopy` and fails `RestoresNone`. A call law on frames
gives `RestoresNone`: if a call never shrinks the dummies, no call step is a restoration
(`restoresNone_of_dummiesGrow`).

Trusted: the mirror `BorrowLoans`, `MintsAbove`, `NoCopy`, `KeepsIds` and `RestoresNone` where
used, and `PairUnique` and `NextAbove` of the start context. This module imports
`BorrowLoanObservation` and `BorrowLoansForest` (for `focus_hole` and `access_ready`).
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

open BorrowOrigins (Instruction BorrowKind Place)

/-! ## Holders and counts -/

/-- The kind of a node that carries a loan id. -/
inductive Holder where
  | loan
  | mutable
  | shared
  | reserved
  deriving DecidableEq, Repr

mutual
/-- The holders of a value, at every depth. -/
def holders : Value A → List (Holder × LoanId)
  | .record _ fields => holdersList fields
  | .mutable id value => (.mutable, id) :: holders value
  | .reserved id => [(.reserved, id)]
  | .loan id => [(.loan, id)]
  | .shared id value => (.shared, id) :: holders value
  | .bottom | .atom _ => []

/-- The holders of a list of values. -/
def holdersList : List (Value A) → List (Holder × LoanId)
  | [] => []
  | value :: rest => holders value ++ holdersList rest
end

mutual
/-- The ids of the holders are the ids. -/
theorem holders_ids : ∀ value : Value A, (holders value).map Prod.snd = ids value
  | .record _ fields => by simp only [holders, ids]; exact holdersList_ids fields
  | .mutable id value => by simp only [holders, ids, List.map_cons, holders_ids value]
  | .reserved _ | .loan _ | .bottom | .atom _ => rfl
  | .shared id value => by simp only [holders, ids, List.map_cons, holders_ids value]

/-- The ids of the holders of a list are its ids. -/
theorem holdersList_ids :
    ∀ values : List (Value A), (holdersList values).map Prod.snd = idsList values
  | [] => rfl
  | value :: rest => by
      simp only [holdersList, idsList, List.map_append, holders_ids value, holdersList_ids rest]
end

theorem holdersList_append : ∀ first second : List (Value A),
    holdersList (first ++ second) = holdersList first ++ holdersList second
  | [], _ => rfl
  | value :: rest, second => by
      simp only [List.cons_append, holdersList, holdersList_append rest second, List.append_assoc]

/-- The holders of one kind and id in a value. -/
def weight (entry : Holder × LoanId) (value : Value A) : Nat :=
  (holders value).countP fun found => decide (found = entry)

/-- The holders of one kind and id in a list of values. -/
def tally (entry : Holder × LoanId) (values : List (Value A)) : Nat :=
  (holdersList values).countP fun found => decide (found = entry)

theorem tally_nil (entry : Holder × LoanId) : tally entry ([] : List (Value A)) = 0 := rfl

theorem tally_cons (entry : Holder × LoanId) (value : Value A) (rest : List (Value A)) :
    tally entry (value :: rest) = weight entry value + tally entry rest := by
  simp [tally, weight, holdersList, List.countP_append]

theorem tally_append (entry : Holder × LoanId) (first second : List (Value A)) :
    tally entry (first ++ second) = tally entry first + tally entry second := by
  simp [tally, holdersList_append, List.countP_append]

theorem tally_perm (entry : Holder × LoanId) {first second : List (Value A)}
    (perm : first.Perm second) : tally entry first = tally entry second := by
  induction perm with
  | nil => rfl
  | cons value _ same => rw [tally_cons, tally_cons, same]
  | swap a b rest => rw [tally_cons, tally_cons, tally_cons, tally_cons]; omega
  | trans _ _ left right => exact left.trans right

/-- `1` for the holder `(kind, id)` itself. -/
def mark (kind : Holder) (id : LoanId) (entry : Holder × LoanId) : Nat :=
  if (kind, id) = entry then 1 else 0

theorem weight_record (entry : Holder × LoanId) (declaration : Nat) (fields : List (Value A)) :
    weight entry (.record declaration fields) = tally entry fields := rfl

theorem weight_mutable (entry : Holder × LoanId) (id : LoanId) (value : Value A) :
    weight entry (.mutable id value) = mark .mutable id entry + weight entry value := by
  simp [weight, holders, List.countP_cons, mark]; omega

theorem weight_shared (entry : Holder × LoanId) (id : LoanId) (value : Value A) :
    weight entry (.shared id value) = mark .shared id entry + weight entry value := by
  simp [weight, holders, List.countP_cons, mark]; omega

theorem weight_loan (entry : Holder × LoanId) (id : LoanId) :
    weight entry (.loan id : Value A) = mark .loan id entry := by
  simp [weight, holders, mark]

theorem weight_reserved (entry : Holder × LoanId) (id : LoanId) :
    weight entry (.reserved id : Value A) = mark .reserved id entry := by
  simp [weight, holders, mark]

theorem weight_bottom (entry : Holder × LoanId) : weight entry (.bottom : Value A) = 0 := rfl

/-- The holders on the frames of a hole. -/
def Hole.weight (entry : Holder × LoanId) : Hole A → Nat
  | .here => 0
  | .field _ before hole after => tally entry before + hole.weight entry + tally entry after
  | .content id hole => mark .mutable id entry + hole.weight entry

theorem weight_plug (entry : Holder × LoanId) (value : Value A) :
    ∀ hole : Hole A, weight entry (hole.plug value) = hole.weight entry + weight entry value
  | .here => by simp [Hole.plug, Hole.weight]
  | .field _ before hole after => by
      simp only [Hole.plug, Hole.weight, weight_record, tally_append, tally_cons,
        weight_plug entry value hole]
      omega
  | .content id hole => by
      simp only [Hole.plug, Hole.weight, weight_mutable, weight_plug entry value hole]
      omega

/-- One value replaced at one hole: the counts move by the two values. -/
theorem tally_replace (entry : Holder × LoanId) {first second pre post : List (Value A)}
    {hole : Hole A} {old new : Value A} (before : first = pre ++ hole.plug old :: post)
    (after : second = pre ++ hole.plug new :: post) :
    tally entry second + weight entry old = tally entry first + weight entry new := by
  subst before after
  simp only [tally_append, tally_cons, weight_plug]
  omega

/-- The holders of all kinds of one id. -/
def held (x : LoanId) (values : List (Value A)) : Nat :=
  tally (.loan, x) values + tally (.mutable, x) values + tally (.shared, x) values +
    tally (.reserved, x) values

theorem tally_eq_zero {x : LoanId} {values : List (Value A)} (absent : x ∉ idsList values)
    (kind : Holder) : tally (kind, x) values = 0 := by
  unfold tally
  rw [List.countP_eq_zero]
  intro found member same
  simp only [decide_eq_true_eq] at same
  subst same
  exact absent (holdersList_ids values ▸ List.mem_map_of_mem (f := Prod.snd) member)

theorem mem_idsList_iff_held {x : LoanId} {values : List (Value A)} :
    x ∈ idsList values ↔ 0 < held x values := by
  constructor
  · intro member
    rw [← holdersList_ids] at member
    obtain ⟨⟨kind, y⟩, inside, same⟩ := List.mem_map.mp member
    simp only at same
    subst same
    have positive : 0 < tally (kind, y) values :=
      List.countP_pos_iff.mpr ⟨_, inside, by simp⟩
    unfold held
    cases kind <;> omega
  · intro positive
    by_contra absent
    simp only [held, tally_eq_zero absent] at positive
    omega

/-! ## The pair invariant -/

/-- The legal counts of one id: no holder, one active pair, or one two-phase pair. -/
abbrev Legal (loans borrows shareds reserveds : Nat) : Prop :=
  loans = borrows ∧ shareds = reserveds ∧ loans + shareds ≤ 1

/-- Every id has legal counts. -/
def PairUnique (values : List (Value A)) : Prop :=
  ∀ x, Legal (tally (.loan, x) values) (tally (.mutable, x) values)
    (tally (.shared, x) values) (tally (.reserved, x) values)

/-- The Boolean check of `PairUnique` over the held ids. -/
def pairUniqueB (values : List (Value A)) : Bool :=
  (idsList values).all fun x => decide (Legal (tally (.loan, x) values)
    (tally (.mutable, x) values) (tally (.shared, x) values) (tally (.reserved, x) values))

theorem pairUniqueB_iff {values : List (Value A)} :
    pairUniqueB values = true ↔ PairUnique values := by
  unfold pairUniqueB PairUnique
  rw [List.all_eq_true]
  constructor
  · intro checked x
    by_cases member : x ∈ idsList values
    · exact of_decide_eq_true (checked x member)
    · simp only [tally_eq_zero member]
      decide
  · intro pairs x _
    exact decide_eq_true (pairs x)

/-- Equal counts keep the invariant. -/
theorem pairUnique_of_tally {first second : List (Value A)}
    (same : ∀ entry, tally entry second = tally entry first) (pairs : PairUnique first) :
    PairUnique second := by
  intro x
  rw [same, same, same, same]
  exact pairs x

/-! ## Interpreter operations -/

/-- A write to a found local replaces it in the value list of the frame. -/
theorem putLocal_split {index : Nat} {new old : Value A} :
    ∀ {locals written : Locals A}, getLocal index locals = some old →
      putLocal index new locals = some written →
        ∃ pre post, locals.map Prod.snd = pre ++ old :: post ∧
          written.map Prod.snd = pre ++ new :: post
  | [], _, found, _ => by simp [getLocal] at found
  | (key, value) :: rest, written, found, put => by
      unfold getLocal at found
      unfold putLocal at put
      split at found
      · rename_i same
        simp only [same, ↓reduceIte, Option.some.injEq] at found put
        subst found put
        exact ⟨[], rest.map Prod.snd, rfl, rfl⟩
      · rename_i different
        simp only [different, ↓reduceIte] at put
        cases inner : putLocal index new rest with
        | none => simp [inner] at put
        | some tail =>
            simp only [inner, Option.map_some, Option.some.injEq, Functor.map] at put
            subst put
            obtain ⟨pre, post, first, second⟩ := putLocal_split found inner
            exact ⟨value :: pre, post, by simp [first], by simp [second]⟩

/-- An assignment adds the holders of the assigned value: the old value moves to a dummy. -/
theorem assign_tally {destination : Nat} {value : Value A} {context next : Context A}
    (assigned : assign destination value context = some next) (entry : Holder × LoanId) :
    tally entry (values next) = tally entry (values context) + weight entry value := by
  unfold assign at assigned
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at assigned
  obtain ⟨old, found, rest⟩ := assigned
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨written, put, rfl⟩ := rest
  obtain ⟨pre, post, first, second⟩ := putLocal_split found put
  simp only [values, first, second, tally_append, tally_cons]
  omega

/-- A successful `endBorrow x` removes one `mutable x` and one `loan x`. -/
theorem endBorrow_tally {x : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) (entry : Holder × LoanId) :
    tally entry (values next) + mark .loan x entry + mark .mutable x entry =
      tally entry (values context) := by
  obtain ⟨restored, borrowHole, loanHole, middle, -, -, ⟨-, pre, post, split, entries⟩, -, -,
    ⟨-, pre', post', split', entries'⟩⟩ := endBorrow_restoresOnce ended
  have first := tally_replace entry split entries
  have second := tally_replace entry split' entries'
  rw [weight_mutable, weight_bottom] at first
  rw [weight_loan] at second
  omega

/-- What a unique rewrite does to the value list. -/
private theorem mapM_cons_some {α β : Type} (f : α → Option β) (head : α) (rest : List α)
    (results : List β) (mapped : (head :: rest).mapM f = some results) :
    ∃ first others, f head = some first ∧ rest.mapM f = some others ∧
      results = first :: others := by
  rw [List.mapM_cons] at mapped
  cases h : f head with
  | none => simp [h] at mapped
  | some first =>
      cases h' : rest.mapM f with
      | none => simp [h, h'] at mapped
      | some others =>
          simp only [h, h', Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at mapped
          exact ⟨first, others, rfl, rfl, mapped.symm⟩

private theorem listOutcome_of_results {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (f : Value A → Option (Value A × List (Value A)))
    (single : ∀ value result, f value = some result → Outcome enter edit test value result) :
    ∀ (values : List (Value A)) (results : List (Value A × List (Value A))),
      values.mapM f = some results → ListOutcome enter edit test values results
  | [], results, mapped => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
      subst mapped
      refine ⟨rfl, fun _ => rfl, fun found none => ?_⟩
      simp at none
  | value :: rest, results, mapped => by
      obtain ⟨first, others, head, tail, rfl⟩ := mapM_cons_some f value rest results mapped
      obtain ⟨length, unchanged, located⟩ := single value first head
      obtain ⟨lengths, unchangedList, locatedList⟩ :=
        listOutcome_of_results f single rest others tail
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append, hitsList]
        omega
      · intro empty
        simp only [List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at empty
        simp only [List.map_cons, unchanged empty.1, unchangedList empty.2]
      · intro found single
        simp only [List.map_cons, List.flatten_cons] at single
        rcases List.append_eq_singleton_iff.mp single with ⟨none, rest⟩ | ⟨here, none⟩
        · obtain ⟨pre, post, hole, old, new, within, split, edited, replaced⟩ :=
            locatedList found rest
          refine ⟨value :: pre, post, hole, old, new, within, ?_, edited, ?_⟩
          · rw [split]; rfl
          · simp only [List.map_cons, unchanged none, replaced]; rfl
        · obtain ⟨hole, old, new, within, split, edited, replaced⟩ := located found here
          refine ⟨[], rest, hole, old, new, within, ?_, edited, ?_⟩
          · rw [split]; rfl
          · simp only [List.map_cons, replaced, unchangedList none]; rfl

/-- A successful unique rewrite replaces one node at one hole of the value list. -/
theorem rewriteUnique_split {enter : Bool} {edit : Edit A} {context next : Context A}
    {found : Value A} (rewritten : rewriteUnique enter edit context = some (found, next)) :
    ∃ (pre post : List (Value A)) (hole : Hole A) (old new : Value A),
      values context = pre ++ hole.plug old :: post ∧ edit old = some (new, found) ∧
        values next = pre ++ hole.plug new :: post := by
  obtain ⟨results, mapped, single, -, entries⟩ := rewriteUnique_sound rewritten
  obtain ⟨-, -, located⟩ := listOutcome_of_results (test := fun value => (edit value).isSome)
    (rewrite enter edit 64) (outcome_of_rewrite (fun _ => rfl) 64) (values context) results
    mapped
  obtain ⟨pre, post, hole, old, new, -, split, edited, replaced⟩ := located found single
  exact ⟨pre, post, hole, old, new, split, edited, entries.trans replaced⟩

/-- `activate x` turns one two-phase pair of `x` into an active pair. -/
theorem activate_tally {x : LoanId} {context next : Context A}
    (activated : activate x context = some next) (entry : Holder × LoanId) :
    tally entry (values next) + mark .shared x entry + mark .reserved x entry =
      tally entry (values context) + mark .loan x entry + mark .mutable x entry := by
  unfold activate at activated
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at activated
  obtain ⟨⟨payload, middle⟩, first, rest⟩ := activated
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨⟨_, last⟩, second, rfl⟩ := rest
  obtain ⟨pre, post, hole, old, new, split, edited, entries⟩ := rewriteUnique_split first
  obtain ⟨pre', post', hole', old', new', split', edited', entries'⟩ :=
    rewriteUnique_split second
  have shapes : old = .shared x payload ∧ new = .loan x := by
    cases old <;> simp only [reduceCtorEq] at edited
    split at edited
    · rename_i same
      simp only [Option.some.injEq, Prod.mk.injEq] at edited
      obtain ⟨rfl, rfl⟩ := edited
      exact ⟨by rw [same], rfl⟩
    · simp at edited
  have shapes' : old' = .reserved x ∧ new' = .mutable x payload := by
    cases old' <;> simp only [reduceCtorEq] at edited'
    split at edited'
    · rename_i same
      simp only [Option.some.injEq, Prod.mk.injEq] at edited'
      obtain ⟨rfl, rfl⟩ := edited'
      exact ⟨by rw [same], rfl⟩
    · simp at edited'
  obtain ⟨rfl, rfl⟩ := shapes
  obtain ⟨rfl, rfl⟩ := shapes'
  have one := tally_replace entry split entries
  have two := tally_replace entry split' entries'
  rw [weight_shared, weight_loan] at one
  rw [weight_reserved, weight_mutable] at two
  dsimp only
  omega

/-- The invariant holds after `activate`. -/
theorem pairUnique_activate {x : LoanId} {context next : Context A}
    (activated : activate x context = some next) (pairs : PairUnique (values context)) :
    PairUnique (values next) ∧ ∀ z, held z (values next) = held z (values context) := by
  have counts := activate_tally activated
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have := pairs z
    have l := counts (.loan, z); have m := counts (.mutable, z)
    have s := counts (.shared, z); have r := counts (.reserved, z)
    by_cases same : z = x
    · subst same
      simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true] at l m s r
      omega
    · simp only [mark, Prod.mk.injEq, Ne.symm same, and_false, ↓reduceIte] at l m s r
      omega
  · have l := counts (.loan, z); have m := counts (.mutable, z)
    have s := counts (.shared, z); have r := counts (.reserved, z)
    unfold held
    by_cases same : z = x
    · subst same
      simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true] at l m s r
      omega
    · simp only [mark, Prod.mk.injEq, Ne.symm same, and_false, ↓reduceIte] at l m s r
      omega


/-- An access runs activations only: it keeps the invariant and the holders of every id. -/
theorem pairUnique_access {place : Place} :
    ∀ (fuel : Nat) {context accessed : Context A} {value : Value A}
      {back : Value A → Value A} {index : Nat},
      access place fuel context = some (value, back, index, accessed) →
        PairUnique (values context) →
          PairUnique (values accessed) ∧ ∀ z, held z (values accessed) = held z (values context)
  | 0, _, _, _, _, _, found, _ => by simp [access] at found
  | fuel + 1, context, accessed, value, back, index, found, pairs => by
      simp only [access, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found
      obtain ⟨old, -, result, -, rest⟩ := found
      cases result with
      | ready child rebuild =>
          simp only [Option.some.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          exact ⟨pairs, fun _ => rfl⟩
      | activate id =>
          simp only [Option.bind_eq_some_iff] at rest
          obtain ⟨middle, activated, rest⟩ := rest
          obtain ⟨middlePairs, middleHeld⟩ := pairUnique_activate activated pairs
          obtain ⟨lastPairs, lastHeld⟩ := pairUnique_access fuel rest middlePairs
          exact ⟨lastPairs, fun z => (lastHeld z).trans (middleHeld z)⟩

/-- A borrow keeps the invariant: it adds one pair of a fresh id. No holder is lost. -/
theorem pairUnique_borrow {destination : Nat} {kind : BorrowKind} {place : Place}
    {context next : Context A} (borrowed : borrow destination kind place context = some next)
    (pairs : PairUnique (values context)) :
    PairUnique (values next) ∧ ∀ z, held z (values context) ≤ held z (values next) := by
  unfold borrow at borrowed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at borrowed
  obtain ⟨⟨value, back, index, middle⟩, accessed, rest⟩ := borrowed
  obtain ⟨middlePairs, middleHeld⟩ := pairUnique_access 16 accessed pairs
  obtain ⟨source, found, focused⟩ := access_ready accessed
  obtain ⟨hole, plugged, backs⟩ := focus_hole focused
  split at rest
  · simp at rest
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨id, minted, locals, put, assigned⟩ := rest
  have absent := (fresh_not_mem minted).2
  have zero := fun kind => tally_eq_zero (values := values middle) absent kind
  have moved : ∀ (written : Value A) (entry : Holder × LoanId),
      putLocal index (back written) middle.locals = some locals →
        tally entry (values { middle with locals, next := middle.next + 1 }) +
          weight entry value = tally entry (values middle) + weight entry written := by
    intro written entry wrote
    obtain ⟨pre, post, first, second⟩ := putLocal_split found wrote
    simp only [values, first, second, tally_append, tally_cons, backs, plugged, weight_plug]
    omega
  have shift : ∀ (written reference : Value A),
      putLocal index (back written) middle.locals = some locals →
        assign destination reference { middle with locals, next := middle.next + 1 } =
          some next → ∀ entry, tally entry (values next) + weight entry value =
            tally entry (values middle) + weight entry written + weight entry reference := by
    intro written reference wrote set entry
    have := moved written entry wrote
    rw [assign_tally set entry]
    omega
  have finish : ∀ (kindA kindB : Holder), kindA ≠ kindB →
      (∀ entry, tally entry (values next) =
        tally entry (values middle) + mark kindA id entry + mark kindB id entry) →
      (kindA = .loan ∧ kindB = .mutable ∨ kindA = .shared ∧ kindB = .reserved) →
      PairUnique (values next) ∧ ∀ z, held z (values context) ≤ held z (values next) := by
    intro kindA kindB _ counts kinds
    refine ⟨fun z => ?_, fun z => ?_⟩
    · have := middlePairs z
      have l := counts (.loan, z); have m := counts (.mutable, z)
      have s := counts (.shared, z); have r := counts (.reserved, z)
      by_cases same : z = id
      · subst same
        have := zero .loan; have := zero .mutable; have := zero .shared; have := zero .reserved
        rcases kinds with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true]
            at l m s r <;> omega
      · simp only [mark, Prod.mk.injEq, Ne.symm same, and_false, ↓reduceIte] at l m s r
        omega
    · rw [← middleHeld z]
      unfold held
      have l := counts (.loan, z); have m := counts (.mutable, z)
      have s := counts (.shared, z); have r := counts (.reserved, z)
      omega
  cases kind with
  | mutable =>
      have counts := shift (.loan id) (.mutable id value) put assigned
      refine finish .loan .mutable (by decide) (fun entry => ?_) (Or.inl ⟨rfl, rfl⟩)
      have := counts entry
      rw [weight_loan, weight_mutable] at this
      omega
  | reserved =>
      have counts := shift (.shared id value) (.reserved id) put assigned
      refine finish .shared .reserved (by decide) (fun entry => ?_) (Or.inr ⟨rfl, rfl⟩)
      have := counts entry
      rw [weight_shared, weight_reserved] at this
      omega

/-- No non-call step breaks the invariant or loses a holder. -/
theorem pairUnique_nonCall (calls : Calls A) {instruction : Instruction}
    (nonCall : ∀ statement callee argument destination unwind,
      instruction ≠ .call statement callee argument destination unwind)
    {context next : Context A} (stepped : step calls instruction context = some next)
    (pairs : PairUnique (values context)) :
    PairUnique (values next) ∧ ∀ z, held z (values context) ≤ held z (values next) := by
  cases instruction with
  | live statement index =>
      simp only [step] at stepped
      split at stepped
      · simp at stepped
      · simp only [Option.some.injEq] at stepped
        subst stepped
        have same : ∀ entry, tally entry (values { context with
            locals := (index, .bottom) :: context.locals }) = tally entry (values context) := by
          intro entry
          simp [values, tally_cons, weight_bottom]
        exact ⟨pairUnique_of_tally same pairs, fun z => by simp [held, same]⟩
  | dead statement index =>
      have kept := storageDead_keeps_values index context next stepped
      have same := fun entry => tally_perm entry kept
      exact ⟨pairUnique_of_tally same pairs, fun z => by simp [held, same]⟩
  | borrow statement destination kind place => exact pairUnique_borrow stepped pairs
  | call statement callee argument destination unwind =>
      exact absurd rfl (nonCall statement callee argument destination unwind)
  | ret _ => simp [step] at stepped
  | unwind _ => simp [step] at stepped

/-- The call law: from an input with the invariant, the result and output have it. A call
places an id into a new pair only when the id has no other holder. -/
def NoCopy (calls : Calls A) : Prop :=
  ∀ callee input result output, calls callee input = some (result, output) →
    PairUnique (values input) → PairUnique (result :: values output)

/-- The call law for the ledger: a call drops no id of its input. -/
def KeepsIds (calls : Calls A) : Prop :=
  ∀ callee input result output, calls callee input = some (result, output) →
    ∀ z ∈ contextIds input, z ∈ idsList (result :: values output)

/-- A call step: the callee input has the holders of the context, and the context after the step
has the holders of the result and the output. -/
theorem call_tally {calls : Calls A} {statement callee argument destination : Nat}
    {unwind : List Instruction} {context next : Context A}
    (stepped : step calls (.call statement callee argument destination unwind) context =
      some next) :
    ∃ input result output, calls callee input = some (result, output) ∧
      (∀ entry, tally entry (values input) = tally entry (values context)) ∧
      ∀ entry, tally entry (values next) = tally entry (result :: values output) := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
  obtain ⟨value, found, rest⟩ := stepped
  simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at rest
  obtain ⟨-, locals, put, ⟨result, output⟩, called, assigned⟩ := rest
  refine ⟨_, result, output, called, fun entry => ?_, fun entry => ?_⟩
  · obtain ⟨pre, post, first, second⟩ := putLocal_split found put
    simp only [values, List.flatten_cons, List.map_append, List.map_cons, List.map_nil, first,
      second, tally_append, tally_cons, tally_nil, weight_bottom]
    omega
  · have moved := assign_tally assigned entry
    dsimp only at moved
    rw [moved, tally_cons]
    omega

/-- Under `NoCopy`, a call step keeps the invariant. -/
theorem pairUnique_call {calls : Calls A} (copy : NoCopy calls)
    {statement callee argument destination : Nat} {unwind : List Instruction}
    {context next : Context A}
    (stepped : step calls (.call statement callee argument destination unwind) context =
      some next)
    (pairs : PairUnique (values context)) : PairUnique (values next) := by
  obtain ⟨input, result, output, called, inputSame, nextSame⟩ := call_tally stepped
  have inputPairs := pairUnique_of_tally inputSame pairs
  exact pairUnique_of_tally nextSame (copy callee input result output called inputPairs)

/-- Under `NoCopy`, every step keeps the invariant. -/
theorem pairUnique_step {calls : Calls A} (copy : NoCopy calls) {instruction : Instruction}
    {context next : Context A} (stepped : step calls instruction context = some next)
    (pairs : PairUnique (values context)) : PairUnique (values next) := by
  cases instruction with
  | call statement callee argument destination unwind => exact pairUnique_call copy stepped pairs
  | _ => exact (pairUnique_nonCall calls (fun _ _ _ _ _ same => by cases same) stepped pairs).1

/-- `endBorrow` keeps the invariant. -/
theorem pairUnique_endBorrow {x : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) (pairs : PairUnique (values context)) :
    PairUnique (values next) := by
  have counts := endBorrow_tally ended
  intro z
  have := pairs z
  have l := counts (.loan, z); have m := counts (.mutable, z)
  have s := counts (.shared, z); have r := counts (.reserved, z)
  by_cases same : z = x
  · subst same
    simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true] at l m s r
    omega
  · simp only [mark, Prod.mk.injEq, Ne.symm same, and_false, ↓reduceIte] at l m s r
    omega

/-- Removal: under the invariant, a successful `endBorrow x` removes `x` from the context. -/
theorem endBorrow_removes {x : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) (pairs : PairUnique (values context)) :
    x ∉ contextIds next := by
  have counts := endBorrow_tally ended
  have := pairs x
  have l := counts (.loan, x); have m := counts (.mutable, x)
  have s := counts (.shared, x); have r := counts (.reserved, x)
  simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true] at l m s r
  intro member
  have positive := mem_idsList_iff_held.mp member
  unfold held at positive
  omega

/-- `endBorrow x` keeps every other id. -/
theorem endBorrow_keeps {x z : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) (different : z ≠ x)
    (member : z ∈ contextIds context) : z ∈ contextIds next := by
  have counts := endBorrow_tally ended
  have l := counts (.loan, z); have m := counts (.mutable, z)
  have s := counts (.shared, z); have r := counts (.reserved, z)
  simp only [mark, Prod.mk.injEq, Ne.symm different, and_false, ↓reduceIte] at l m s r
  have positive := mem_idsList_iff_held.mp member
  apply mem_idsList_iff_held.mpr
  unfold held at positive ⊢
  omega

/-- Under `NoCopy`, every edge keeps the invariant. -/
theorem pairUnique_apply {calls : Calls A} (copy : NoCopy calls) {edge : Edge}
    {context next : Context A} (applied : edge.apply calls context = some next)
    (pairs : PairUnique (values context)) : PairUnique (values next) := by
  cases edge with
  | instr instruction => exact pairUnique_step copy applied pairs
  | finish x => exact pairUnique_endBorrow applied pairs

/-- Under `KeepsIds`, an edge keeps every id except the one it ends. -/
theorem apply_keeps {calls : Calls A} (keeps : KeepsIds calls) {edge : Edge}
    {context next : Context A} (applied : edge.apply calls context = some next)
    (pairs : PairUnique (values context)) {z : LoanId} (member : z ∈ contextIds context) :
    z ∈ contextIds next ∨ edge = .finish z := by
  cases edge with
  | finish x =>
      by_cases same : z = x
      · exact Or.inr (by rw [same])
      · exact Or.inl (endBorrow_keeps applied same member)
  | instr instruction =>
      left
      simp only [Edge.apply] at applied
      cases instruction with
      | call statement callee argument destination unwind =>
          obtain ⟨input, result, output, called, inputSame, nextSame⟩ := call_tally applied
          have inInput : z ∈ contextIds input := mem_idsList_iff_held.mpr (by
            have := mem_idsList_iff_held.mp member
            unfold held at this ⊢
            simp only [inputSame]
            exact this)
          have inOutput := mem_idsList_iff_held.mp (keeps callee input result output called z
            inInput)
          apply mem_idsList_iff_held.mpr
          unfold held at inOutput ⊢
          simp only [nextSame]
          exact inOutput
      | _ =>
          exact mem_idsList_iff_held.mpr (Nat.lt_of_lt_of_le (mem_idsList_iff_held.mp member)
            ((pairUnique_nonCall calls (fun _ _ _ _ _ same => by cases same) applied pairs).2 z))


/-- Under `NoCopy`, a walk keeps the invariant. -/
theorem pairUnique_walk {calls : Calls A} (copy : NoCopy calls) :
    ∀ (history : List Edge) {context last : Context A}, PairUnique (values context) →
      walk calls context history = some last → PairUnique (values last)
  | [], _, _, pairs, walked => by
      simp only [walk, Option.some.injEq] at walked
      exact walked ▸ pairs
  | edge :: rest, context, last, pairs, walked => by
      simp only [walk, Option.bind_eq_some_iff] at walked
      obtain ⟨middle, applied, walked⟩ := walked
      exact pairUnique_walk copy rest (pairUnique_apply copy applied pairs) walked

/-- A run is the walk of its instruction edges. -/
theorem run_eq_walk (calls : Calls A) :
    ∀ (body : List Instruction) (context : Context A),
      run calls body context = walk calls context (body.map .instr)
  | [], _ => rfl
  | instruction :: rest, context => by
      simp only [run, List.map_cons, walk, Edge.apply]
      cases step calls instruction context with
      | none => rfl
      | some middle => exact run_eq_walk calls rest middle

/-- Under `NoCopy`, a run keeps the invariant. -/
theorem pairUnique_run {calls : Calls A} (copy : NoCopy calls) (body : List Instruction)
    {context last : Context A} (pairs : PairUnique (values context))
    (ran : run calls body context = some last) : PairUnique (values last) :=
  pairUnique_walk copy (body.map .instr) pairs (by rw [← run_eq_walk]; exact ran)

/-- One-shot law: under `MintsAbove`, `NoCopy`, `NextAbove root` and `PairUnique root`, two end
edges on one path never restore one origin. -/
theorem restored_once {calls : Calls A} (oracle : MintsAbove calls) (copy : NoCopy calls)
    {root : Context A} (above : NextAbove root) (pairs : PairUnique (values root))
    {history later : List Edge} {context ended last : Context A} {x y : LoanId}
    {found : List Edge × Nat} (reached : walk calls root history = some context)
    (restored : endBorrow x context = some ended)
    (walked : walk calls ended later = some last)
    (first : originOf calls root history x = some found)
    (second : originOf calls root (history ++ [.finish x] ++ later) y = some found) :
    endBorrow y last = none :=
  restored_once_of_gone oracle above reached restored
    (endBorrow_removes restored (pairUnique_walk copy history pairs reached)) walked first
    second

/-! ## The accounting partition -/

/-- The restored origins along a history, in order. -/
def ledger (calls : Calls A) (root : Context A) (history : List Edge) : List (List Edge × Nat) :=
  (available calls root [] history).map Prod.fst

/-- An origin of an id that the reached context holds. -/
def Outstanding (calls : Calls A) (root : Context A) (history : List Edge) (context : Context A)
    (origin : List Edge × Nat) : Prop :=
  ∃ x ∈ contextIds context, originOf calls root history x = some origin

/-- An origin that is outstanding at some prefix of the history. -/
def MintedOrigin (calls : Calls A) (root : Context A) (history : List Edge)
    (origin : List Edge × Nat) : Prop :=
  ∃ length ≤ history.length, ∃ context,
    walk calls root (history.take length) = some context ∧
    Outstanding calls root (history.take length) context origin

/-- The number of end edges. -/
def finishCount (history : List Edge) : Nat :=
  history.countP fun edge => match edge with
    | .finish _ => true
    | .instr _ => false

/-- The raw id that origin data name. -/
def originRaw (calls : Calls A) (root : Context A) (origin : List Edge × Nat) : LoanId :=
  ⟨mintBase calls root origin.1 + origin.2⟩

private theorem minted_extend {calls : Calls A} {root : Context A} {history : List Edge}
    {edge : Edge} {origin : List Edge × Nat} (minted : MintedOrigin calls root history origin) :
    MintedOrigin calls root (history ++ [edge]) origin := by
  obtain ⟨length, bound, context, walked, outstanding⟩ := minted
  refine ⟨length, by simp; omega, context, ?_⟩
  rw [List.take_append_of_le_length bound]
  exact ⟨walked, outstanding⟩

private theorem minted_here {calls : Calls A} {root context : Context A} {history : List Edge}
    {origin : List Edge × Nat} (reached : walk calls root history = some context)
    (outstanding : Outstanding calls root history context origin) :
    MintedOrigin calls root history origin :=
  ⟨history.length, Nat.le_refl _, context, by rw [List.take_length]; exact reached,
    by rw [List.take_length]; exact outstanding⟩

private theorem minted_cases {calls : Calls A} {root context : Context A} {history : List Edge}
    {edge : Edge} {origin : List Edge × Nat}
    (reached : walk calls root (history ++ [edge]) = some context)
    (minted : MintedOrigin calls root (history ++ [edge]) origin) :
    MintedOrigin calls root history origin ∨
      Outstanding calls root (history ++ [edge]) context origin := by
  obtain ⟨length, bound, other, walked, outstanding⟩ := minted
  by_cases whole : length = history.length + 1
  · subst whole
    rw [List.take_of_length_le (by simp)] at walked outstanding
    rw [reached] at walked
    cases walked
    exact Or.inr outstanding
  · have short : length ≤ history.length := by simp at bound; omega
    rw [List.take_append_of_le_length short] at walked outstanding
    exact Or.inl ⟨length, short, other, walked, outstanding⟩

/-- The accounting partition of loan origins at every prefix. Under `MintsAbove`, `NoCopy`,
`KeepsIds`, `NextAbove root` and `PairUnique root`: every restored origin names an id that is
gone and stays below `next`; no origin is restored twice; the observer holds one entry per end
edge; and the minted origins are exactly the outstanding ones and the restored ones. -/
theorem ledger_partition {calls : Calls A} (oracle : MintsAbove calls) (copy : NoCopy calls)
    (keeps : KeepsIds calls) {root : Context A} (above : NextAbove root)
    (pairs : PairUnique (values root)) :
    ∀ (history : List Edge) {context : Context A}, walk calls root history = some context →
      (∀ origin ∈ ledger calls root history,
        originRaw calls root origin ∉ contextIds context ∧
          (originRaw calls root origin).index < context.next) ∧
      (ledger calls root history).Nodup ∧
      (available calls root [] history).length = finishCount history ∧
      ∀ origin, MintedOrigin calls root history origin ↔
        Outstanding calls root history context origin ∨ origin ∈ ledger calls root history := by
  intro history
  induction history using List.reverseRecOn with
  | nil =>
      intro context reached
      simp only [walk, Option.some.injEq] at reached
      subst reached
      have empty : ledger calls root ([] : List Edge) = [] := rfl
      refine ⟨by simp [empty], by simp [empty], rfl, fun origin => ?_⟩
      simp only [empty, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨length, -, other, walked, outstanding⟩
        simp only [List.take_nil, walk, Option.some.injEq] at walked outstanding
        subst walked
        exact outstanding
      · exact minted_here rfl
  | append_singleton history edge induction =>
      intro last reached
      have split := reached
      rw [walk_append] at split
      cases middleWalk : walk calls root history with
      | none => simp [middleWalk] at split
      | some context =>
      have applied : edge.apply calls context = some last := by
        simpa [middleWalk, walk] using split
      obtain ⟨gone, nodup, length, parts⟩ := induction middleWalk
      have contextPairs := pairUnique_walk copy history pairs middleWalk
      have contextAbove := (nextAbove_walk calls oracle history root context above middleWalk).1
      obtain ⟨grows, added⟩ := apply_ids calls oracle applied
      have availableSnoc := available_snoc calls root [] middleWalk applied
      have ledgerSnoc : ledger calls root (history ++ [edge]) =
          ledger calls root history ++ (emitted calls root history context edge).map Prod.fst := by
        simp [ledger, availableSnoc]
      have stable : ∀ z ∈ contextIds context,
          originOf calls root (history ++ [edge]) z = originOf calls root history z :=
        fun z member => originOf_stable oracle [edge] middleWalk (contextAbove z member)
      have oldGone : ∀ origin ∈ ledger calls root history,
          originRaw calls root origin ∉ contextIds last ∧
            (originRaw calls root origin).index < last.next := by
        intro origin member
        obtain ⟨absent, below⟩ := gone origin member
        refine ⟨fun held => ?_, by omega⟩
        rcases added _ held with old | ⟨low, -⟩
        · exact absent old
        · omega
      cases edge with
      | instr instruction =>
          have none : emitted calls root history context (.instr instruction) = [] := rfl
          rw [none, List.map_nil, List.append_nil] at ledgerSnoc
          rw [none, List.append_nil] at availableSnoc
          refine ⟨by rw [ledgerSnoc]; exact oldGone, by rw [ledgerSnoc]; exact nodup, ?_,
            fun origin => ?_⟩
          · rw [availableSnoc, length]
            simp [finishCount, List.countP_append]
          · rw [ledgerSnoc]
            constructor
            · intro minted
              rcases minted_cases reached minted with old | here
              · rcases (parts origin).mp old with ⟨z, member, found⟩ | restored
                · left
                  rcases apply_keeps keeps applied contextPairs member with kept | finished
                  · exact ⟨z, kept, (stable z member).trans found⟩
                  · cases finished
                · exact Or.inr restored
              · exact Or.inl here
            · rintro (outstanding | restored)
              · exact minted_here reached outstanding
              · exact minted_extend ((parts origin).mpr (Or.inr restored))
      | finish x =>
          have ended : endBorrow x context = some last := applied
          have xHeld := held_of_endBorrow ended
          obtain ⟨found, origin⟩ :=
            Option.isSome_iff_exists.mp (originOf_live oracle middleWalk xHeld)
          obtain ⟨restored, scanned, -⟩ := endBorrow_restoresAt ended
          have one : emitted calls root history context (.finish x) = [(found, restored)] := by
            simp [emitted, scanned, origin]
          rw [one] at ledgerSnoc availableSnoc
          simp only [List.map_cons, List.map_nil] at ledgerSnoc
          have raw : originRaw calls root found = x := (originOf_raw origin).symm
          have xGone := endBorrow_removes ended contextPairs
          refine ⟨?_, ?_, ?_, fun origin' => ?_⟩
          · rw [ledgerSnoc]
            intro other member
            rcases List.mem_append.mp member with old | new
            · exact oldGone other old
            · rw [List.mem_singleton.mp new, raw]
              have := contextAbove x xHeld
              exact ⟨xGone, by omega⟩
          · rw [ledgerSnoc, List.nodup_append]
            refine ⟨nodup, List.nodup_singleton _, fun a member b new same => ?_⟩
            rw [List.mem_singleton.mp new] at same
            subst same
            exact (gone a member).1 (by rw [raw]; exact xHeld)
          · rw [availableSnoc, List.length_append, length]
            simp [finishCount, List.countP_append]
          · rw [ledgerSnoc]
            constructor
            · intro minted
              rcases minted_cases reached minted with old | here
              · rcases (parts origin').mp old with ⟨z, member, found'⟩ | restoredOld
                · by_cases same : z = x
                  · subst same
                    rw [origin] at found'
                    cases found'
                    exact Or.inr (by simp)
                  · rcases apply_keeps keeps applied contextPairs member with kept | finished
                    · exact Or.inl ⟨z, kept, (stable z member).trans found'⟩
                    · cases finished
                      exact absurd rfl same
                · exact Or.inr (List.mem_append_left _ restoredOld)
              · exact Or.inl here
            · rintro (outstanding | restoredNow)
              · exact minted_here reached outstanding
              · rcases List.mem_append.mp restoredNow with old | new
                · exact minted_extend ((parts origin').mpr (Or.inr old))
                · rw [List.mem_singleton.mp new]
                  exact minted_extend (minted_here middleWalk ⟨x, xHeld, origin⟩)

/-- No origin is both outstanding and restored. -/
theorem outstanding_not_restored {calls : Calls A} (oracle : MintsAbove calls)
    (copy : NoCopy calls) (keeps : KeepsIds calls) {root : Context A} (above : NextAbove root)
    (pairs : PairUnique (values root)) {history : List Edge} {context : Context A}
    (reached : walk calls root history = some context) (origin : List Edge × Nat) :
    ¬ (Outstanding calls root history context origin ∧
      origin ∈ ledger calls root history) := by
  rintro ⟨⟨x, member, found⟩, restored⟩
  have raw : x = originRaw calls root origin := originOf_raw found
  exact ((ledger_partition oracle copy keeps above pairs history reached).1 origin restored).1
    (raw ▸ member)

/-- Occurrence-level exactness: under the ledger premises and `RestoresNone`, the observer holds
one entry per end edge, no entry twice, and exactly the profile. -/
theorem occurrence_exact {calls : Calls A} (silent : RestoresNone calls)
    (oracle : MintsAbove calls) (copy : NoCopy calls) (keeps : KeepsIds calls)
    {root : Context A} (above : NextAbove root) (pairs : PairUnique (values root))
    {history : List Edge} {context : Context A}
    (reached : walk calls root history = some context) :
    (available calls root [] history).Nodup ∧
      (available calls root [] history).length = finishCount history ∧
      ∀ witness, witness ∈ available calls root [] history ↔
        Profile calls root [] history witness := by
  obtain ⟨-, nodup, length, -⟩ := ledger_partition oracle copy keeps above pairs history reached
  exact ⟨List.Nodup.of_map Prod.fst nodup, length,
    fun witness => available_iff silent root [] history witness⟩

/-! ## Call laws: pins and a frame law -/

/-- The callee input of the call edge on `dupPath`. -/
def dupInput : Context Nat :=
  { locals := [(1, .atom 9)],
    callers := [[(1, .shared ⟨0⟩ (.atom 5)), (2, .reserved ⟨0⟩), (3, .bottom),
      (4, .bottom)]],
    dummies := [.bottom], roots := [], next := 1 }

/-- `dupCalls` maps an input with the invariant to an output with two pairs of `⟨0⟩`. -/
theorem dupCalls_not_noCopy :
    PairUnique (values dupInput) ∧ dupCalls 0 dupInput = some (.bottom, dupOut) ∧
      ¬ PairUnique (Value.bottom :: values dupOut) ∧ ¬ NoCopy dupCalls := by
  have input : PairUnique (values dupInput) := pairUniqueB_iff.mp rfl
  have output : ¬ PairUnique (Value.bottom :: values dupOut) := fun checked =>
    absurd (pairUniqueB_iff.mpr checked) (by decide)
  exact ⟨input, rfl, output, fun copy => output (copy 0 dupInput _ _ rfl input)⟩

/-- `NoCopy` does not follow from `MintsAbove` and `RestoresNone`. -/
theorem noCopy_not_of_mintsAbove :
    MintsAbove dupCalls ∧ RestoresNone dupCalls ∧ ¬ NoCopy dupCalls :=
  ⟨twice_restored.1, twice_restored.2.1, dupCalls_not_noCopy.2.2.2⟩

/-- A call oracle that resets `next`. -/
def rewindCalls : Calls Nat := fun _ input => some (.bottom, { input with next := 0 })

/-- `NoCopy` does not give `MintsAbove`. -/
theorem rewindCalls_noCopy : NoCopy rewindCalls ∧ ¬ MintsAbove rewindCalls := by
  refine ⟨fun _ input result output called pairs => ?_, fun oracle => ?_⟩
  · simp only [rewindCalls, Option.some.injEq, Prod.mk.injEq] at called
    obtain ⟨rfl, rfl⟩ := called
    exact pairUnique_of_tally (fun entry => by rw [tally_cons, weight_bottom, Nat.zero_add]; rfl)
      pairs
  · have := (oracle 0 { forkRoot with next := 1 } _ _ rfl).1
    simp at this

/-- `NoCopy` does not give `RestoresNone`. -/
theorem silentCalls_noCopy : NoCopy silentCalls ∧ ¬ RestoresNone silentCalls := by
  refine ⟨fun _ input result output called _ => ?_, silent_call_breaks_completeness.2.2.1⟩
  simp only [silentCalls] at called
  split at called
  · simp only [Option.some.injEq, Prod.mk.injEq] at called
    obtain ⟨rfl, rfl⟩ := called
    exact pairUniqueB_iff.mp rfl
  · simp at called

/-- A frame law on calls: a callee never shrinks the dummies. `leave` only prepends to them. -/
def DummiesGrow (calls : Calls A) : Prop :=
  ∀ callee input result output, calls callee input = some (result, output) →
    input.dummies.length ≤ output.dummies.length

private theorem assign_dummies {destination : Nat} {value : Value A} {context next : Context A}
    (assigned : assign destination value context = some next) :
    next.dummies.length = context.dummies.length + 1 := by
  unfold assign at assigned
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at assigned
  obtain ⟨old, -, rest⟩ := assigned
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨_, -, rfl⟩ := rest
  simp

/-- Under `DummiesGrow`, no call step is a restoration: the step adds a dummy. -/
theorem restoresNone_of_dummiesGrow {calls : Calls A} (grow : DummiesGrow calls) :
    RestoresNone calls := by
  intro statement callee argument destination unwind context next id stepped restores
  have same := restoresOnce_shape restores
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
  obtain ⟨value, -, rest⟩ := stepped
  simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at rest
  obtain ⟨-, locals, -, ⟨result, output⟩, called, assigned⟩ := rest
  have grows := grow callee _ result output called
  have count := assign_dummies assigned
  have length := congrArg (fun layout => layout.2.2.1) same
  simp only [shape] at length grows count
  omega

/-- The silent call shrinks the dummies. -/
theorem silentCalls_not_dummiesGrow : ¬ DummiesGrow silentCalls := fun grow =>
  silent_call_breaks_completeness.2.2.1 (restoresNone_of_dummiesGrow grow)

/-- The context after the silent call edge. -/
def silentOutStep : Context Nat :=
  { locals := [(1, .bottom), (2, .atom 3), (3, .bottom)], callers := [], dummies := [.bottom],
    roots := [.atom 7], next := 1 }

/-- The callee input of the silent call edge. -/
def silentInput : Context Nat :=
  { locals := [(1, .atom 3)],
    callers := [[(1, .mutable ⟨0⟩ (.atom 7)), (2, .bottom), (3, .bottom)]],
    dummies := [.bottom], roots := [.loan ⟨0⟩], next := 1 }

/-- `KeepsIds` is needed for the partition: the silent call drops the pair of `⟨0⟩` without an
end, so its origin is minted, not outstanding and not restored. `NoCopy`, `MintsAbove`,
`NextAbove` and `PairUnique` hold. -/
theorem silent_call_breaks_partition :
    NoCopy silentCalls ∧ MintsAbove silentCalls ∧ NextAbove silentRoot ∧
      PairUnique (values silentRoot) ∧ ¬ KeepsIds silentCalls ∧
      walk silentCalls silentRoot [silentEdge] = some silentOutStep ∧
      MintedOrigin silentCalls silentRoot [silentEdge] ([], 0) ∧
      ¬ Outstanding silentCalls silentRoot [silentEdge] silentOutStep ([], 0) ∧
      ledger silentCalls silentRoot [silentEdge] = [] := by
  obtain ⟨mints, above, -, -, -⟩ := silent_call_breaks_completeness
  refine ⟨silentCalls_noCopy.1, mints, above, pairUniqueB_iff.mp rfl, fun keeps => ?_, rfl,
    minted_extend (history := []) (minted_here rfl ⟨⟨0⟩, holds_iff.mp rfl, rfl⟩), ?_, rfl⟩
  · have := keeps 0 silentInput _ _ rfl ⟨0⟩ (holds_iff.mp rfl)
    simp [silentOut, values, idsList, ids] at this
  · rintro ⟨x, member, -⟩
    simp [silentOutStep, contextIds, values, idsList, ids] at member

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Holder' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Holder

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holders' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holders

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holdersList' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holdersList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holders_ids' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holders_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holdersList_ids' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holdersList_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holdersList_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holdersList_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_nil

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_cons

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_perm

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mark' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mark

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_record' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_record

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_mutable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_mutable

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_shared

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_loan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_reserved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_reserved

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_bottom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_bottom

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole.weight' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole.weight

/-- info: 'Minerva.Verification.Issy.BorrowLoans.weight_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.weight_plug

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_replace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_replace

/-- info: 'Minerva.Verification.Issy.BorrowLoans.held' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tally_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tally_eq_zero

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_idsList_iff_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_idsList_iff_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Legal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Legal

/-- info: 'Minerva.Verification.Issy.BorrowLoans.PairUnique' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.PairUnique

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUniqueB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUniqueB

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUniqueB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUniqueB_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_of_tally' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_of_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.putLocal_split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.putLocal_split

/-- info: 'Minerva.Verification.Issy.BorrowLoans.assign_tally' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.assign_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_tally' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_split

/-- info: 'Minerva.Verification.Issy.BorrowLoans.activate_tally' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.activate_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_activate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_activate

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_access' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_access

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_borrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_nonCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_nonCall

/-- info: 'Minerva.Verification.Issy.BorrowLoans.NoCopy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.NoCopy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.KeepsIds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.KeepsIds

/-- info: 'Minerva.Verification.Issy.BorrowLoans.call_tally' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.call_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_call

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_step

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_endBorrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_endBorrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_removes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_removes

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_apply

/-- info: 'Minerva.Verification.Issy.BorrowLoans.apply_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.apply_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_walk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.run_eq_walk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.run_eq_walk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.pairUnique_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.pairUnique_run

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restored_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restored_once

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ledger' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ledger

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Outstanding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Outstanding

/-- info: 'Minerva.Verification.Issy.BorrowLoans.MintedOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.MintedOrigin

/-- info: 'Minerva.Verification.Issy.BorrowLoans.finishCount' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.finishCount

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originRaw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originRaw

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ledger_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ledger_partition

/-- info: 'Minerva.Verification.Issy.BorrowLoans.outstanding_not_restored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.outstanding_not_restored

/-- info: 'Minerva.Verification.Issy.BorrowLoans.occurrence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.occurrence_exact

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupInput' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupInput

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dupCalls_not_noCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dupCalls_not_noCopy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.noCopy_not_of_mintsAbove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.noCopy_not_of_mintsAbove

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewindCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewindCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewindCalls_noCopy' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewindCalls_noCopy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentCalls_noCopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentCalls_noCopy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.DummiesGrow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.DummiesGrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoresNone_of_dummiesGrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoresNone_of_dummiesGrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentCalls_not_dummiesGrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentCalls_not_dummiesGrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentOutStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentOutStep

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silentInput' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silentInput

/-- info: 'Minerva.Verification.Issy.BorrowLoans.silent_call_breaks_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.silent_call_breaks_partition
