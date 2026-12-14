import Minerva.Verification.Issy.BorrowLoans

/-! One-step restoration of a borrow.

This module states the one-step restoration law for `endBorrow`. `endBorrow id` changes
a context at exactly two nodes. In the region that the first scan reads (borrow contents and
shared payloads excluded), exactly one active borrow `mutable id w` exists; it becomes `bottom`.
The content `w` passes the interpreter's clean check. Then exactly one `loan id` exists in the
region that the second scan reads (borrow contents included, shared payloads excluded); it
becomes `w`. The frame layout and every other value stay unchanged. `endBorrow_restoresOnce`
proves this for every successful step. The converse, `endBorrow_of_restoresOnce`, holds when
every context value has depth below the interpreter's structural bound 64. So
`endBorrow_eq_some_iff` characterizes the step on such contexts. The bound is a sufficient
premise: `depth` also counts shared payloads, which the two rewrite scans never enter.

A position is a one-hole context `Hole` through record fields and borrow contents. A context
value list is `values`; `Replaces` states that the frame layout is unchanged and that the value
lists differ at one entry. `hits` counts matching nodes in the region that the interpreter
scans: it stops at a matching node and enters borrow contents only when asked.

The corollaries generalize the trace laws of `LifecycleLoans`. A context without exactly one
such borrow refuses the step (`endBorrow_eq_none_of_hits`). A step creates no loan
(`endBorrow_loans_le`), so after a restoration list that starts with `id`, `endBorrow id` is
refused (`restore_consumed`). No uniqueness of identities is assumed.

Placement. This module extends the existing Issy loan lane of `BorrowLoans` and
`LifecycleLoans` and adds no new family. It is a sibling of `BorrowLoans` in the same namespace
and imports only `BorrowLoans`. So the import closures that contain `BorrowLoans`, and the
replay of `proofs/Issy/lifecycle-origins.py`, stay unchanged.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

/-! ## Positions, counts and depth -/

/-- A one-hole context of a value: the path from the value to one node, through record fields
and borrow contents. -/
inductive Hole (A : Type) where
  | here
  | field (declaration : Nat) (before : List (Value A)) (hole : Hole A) (after : List (Value A))
  | content (id : LoanId) (hole : Hole A)

namespace Hole

/-- Put a node into the hole. -/
def plug : Hole A → Value A → Value A
  | here, value => value
  | field declaration before hole after, value =>
      .record declaration (before ++ hole.plug value :: after)
  | content id hole, value => .mutable id (hole.plug value)

/-- The path enters borrow contents only when `enter` holds. -/
def Within (enter : Bool) : Hole A → Prop
  | here => True
  | field _ _ hole _ => hole.Within enter
  | content _ hole => enter = true ∧ hole.Within enter

end Hole

mutual
/-- The matching nodes that the interpreter scans: a match stops the scan, and borrow contents
are entered only when `enter` holds. Shared payloads are never entered. -/
def hits (enter : Bool) (test : Value A → Bool) : Value A → Nat
  | .record declaration fields =>
      if test (.record declaration fields) then 1 else hitsList enter test fields
  | .mutable id child =>
      if test (.mutable id child) then 1 else if enter then hits enter test child else 0
  | value => if test value then 1 else 0

/-- The scanned matching nodes of a list of values. -/
def hitsList (enter : Bool) (test : Value A → Bool) : List (Value A) → Nat
  | [] => 0
  | value :: rest => hits enter test value + hitsList enter test rest
end

/-- The scanned matching nodes beside the path of a hole. -/
def Hole.beside (enter : Bool) (test : Value A → Bool) : Hole A → Nat
  | .here => 0
  | .field _ before hole after =>
      hitsList enter test before + hole.beside enter test + hitsList enter test after
  | .content _ hole => hole.beside enter test

mutual
/-- The nesting depth through records, borrow contents and shared payloads. -/
def depth : Value A → Nat
  | .record _ fields => depthList fields + 1
  | .mutable _ child => depth child + 1
  | .shared _ child => depth child + 1
  | _ => 0

/-- The largest depth in a list of values. -/
def depthList : List (Value A) → Nat
  | [] => 0
  | value :: rest => max (depth value) (depthList rest)
end

/-- No frame of a hole matches: records never match, and borrow nodes never match when
borrow contents are entered. -/
def FramesMiss (enter : Bool) (test : Value A → Bool) : Prop :=
  (∀ declaration fields, test (.record declaration fields) = false) ∧
    (enter = true → ∀ id child, test (.mutable id child) = false)

theorem hitsList_append (enter : Bool) (test : Value A → Bool) :
    ∀ first second : List (Value A),
      hitsList enter test (first ++ second) =
        hitsList enter test first + hitsList enter test second
  | [], second => by simp [hitsList]
  | value :: rest, second => by
      simp only [List.cons_append, hitsList, hitsList_append enter test rest second]
      omega

private theorem hits_of_test {enter : Bool} {test : Value A → Bool} {value : Value A}
    (matched : test value = true) : hits enter test value = 1 := by
  cases value <;> simp [hits, matched]

private theorem hits_record {enter : Bool} {test : Value A → Bool} {declaration : Nat}
    {fields : List (Value A)} (miss : test (.record declaration fields) = false) :
    hits enter test (.record declaration fields) = hitsList enter test fields := by
  simp [hits, miss]

private theorem hits_mutable {enter : Bool} {test : Value A → Bool} {id : LoanId}
    {child : Value A} (miss : test (.mutable id child) = false) :
    hits enter test (.mutable id child) = if enter then hits enter test child else 0 := by
  simp [hits, miss]

/-- Away from frames, a plugged node adds its own count to the count beside the path. -/
theorem hits_plug {enter : Bool} {test : Value A → Bool} (miss : FramesMiss enter test)
    (value : Value A) :
    ∀ hole : Hole A, hole.Within enter →
      hits enter test (hole.plug value) = hole.beside enter test + hits enter test value
  | .here, _ => by simp [Hole.plug, Hole.beside]
  | .field declaration before hole after, within => by
      simp only [Hole.plug, Hole.beside]
      rw [hits_record (miss.1 _ _), hitsList_append, hitsList,
        hits_plug miss value hole within]
      omega
  | .content id hole, within => by
      obtain ⟨enter_true, within⟩ := within
      simp only [Hole.plug, Hole.beside]
      rw [hits_mutable (miss.2 enter_true _ _), if_pos enter_true,
        hits_plug miss value hole within]

theorem depthList_append :
    ∀ first second : List (Value A),
      depthList (first ++ second) = max (depthList first) (depthList second)
  | [], second => by simp [depthList]
  | value :: rest, second => by
      simp only [List.cons_append, depthList, depthList_append rest second]
      omega

private theorem depth_le_depthList :
    ∀ {values : List (Value A)} {value : Value A}, value ∈ values → depth value ≤ depthList values
  | _ :: rest, value, .head _ => by simp only [depthList]; omega
  | head :: rest, value, .tail _ member => by
      have below := depth_le_depthList member
      simp only [depthList]
      omega

/-- A hole does not increase depth beyond the plugged nodes. -/
theorem depth_plug_mono {small large : Value A} (below : depth small ≤ depth large) :
    ∀ hole : Hole A, depth (hole.plug small) ≤ depth (hole.plug large)
  | .here => below
  | .field _ before hole after => by
      have step := depth_plug_mono below hole
      simp only [Hole.plug, depth, depthList_append, depthList]
      omega
  | .content _ hole => by
      have step := depth_plug_mono below hole
      simp only [Hole.plug, depth]
      omega

/-! ## Frame layout and value lists -/

/-- The frame layout of a context: local keys, caller frame keys, the numbers of dummies and
roots, and the next identity. -/
def shape (context : Context A) : List Nat × List (List Nat) × Nat × Nat × Nat :=
  (context.locals.map Prod.fst, context.callers.map (·.map Prod.fst), context.dummies.length,
    context.roots.length, context.next)

/-- `after` is `before` with one context value replaced: the frame layout and every other value
are unchanged. -/
def Replaces (before after : Context A) (old new : Value A) : Prop :=
  shape after = shape before ∧
    ∃ pre post, values before = pre ++ old :: post ∧ values after = pre ++ new :: post

private theorem pairs_ext {α β : Type} (first second : List (α × β))
    (keys : first.map Prod.fst = second.map Prod.fst)
    (entries : first.map Prod.snd = second.map Prod.snd) : first = second := by
  rw [← List.zip_unzip first, ← List.zip_unzip second, List.unzip_fst, List.unzip_snd,
    List.unzip_fst, List.unzip_snd, keys, entries]

private theorem frames_ext :
    ∀ (first second : List (Locals A)),
      first.map (·.map Prod.fst) = second.map (·.map Prod.fst) →
      first.flatten.map Prod.snd = second.flatten.map Prod.snd → first = second
  | [], [], _, _ => rfl
  | [], _ :: _, keys, _ => by simp at keys
  | _ :: _, [], keys, _ => by simp at keys
  | frame :: rest, frame' :: rest', keys, entries => by
      simp only [List.map_cons, List.cons.injEq] at keys
      simp only [List.flatten_cons, List.map_append] at entries
      have length : (frame.map Prod.snd).length = (frame'.map Prod.snd).length := by
        simpa using congrArg List.length keys.1
      obtain ⟨head, tail⟩ := List.append_inj entries length
      rw [pairs_ext frame frame' keys.1 head, frames_ext rest rest' keys.2 tail]

private theorem flatten_length_of_keys :
    ∀ (first second : List (Locals A)),
      first.map (·.map Prod.fst) = second.map (·.map Prod.fst) →
      (first.flatten.map Prod.snd).length = (second.flatten.map Prod.snd).length
  | [], [], _ => rfl
  | [], _ :: _, keys => by simp at keys
  | _ :: _, [], keys => by simp at keys
  | frame :: rest, frame' :: rest', keys => by
      simp only [List.map_cons, List.cons.injEq] at keys
      have head : frame.length = frame'.length := by simpa using congrArg List.length keys.1
      have tail := flatten_length_of_keys rest rest' keys.2
      simp only [List.flatten_cons, List.map_append, List.length_append, List.length_map] at tail ⊢
      omega

/-- The frame layout and the value list determine a context. -/
theorem context_ext {first second : Context A} (layout : shape first = shape second)
    (entries : values first = values second) : first = second := by
  obtain ⟨locals, callers, dummies, roots, next⟩ := first
  obtain ⟨locals', callers', dummies', roots', next'⟩ := second
  simp only [shape, Prod.mk.injEq] at layout
  obtain ⟨localKeys, callerKeys, dummyCount, rootCount, nextSame⟩ := layout
  simp only [values] at entries
  have localLength : (locals.map Prod.snd).length = (locals'.map Prod.snd).length := by
    simpa using congrArg List.length localKeys
  have callerLength := flatten_length_of_keys callers callers' callerKeys
  have first := List.append_inj entries (by simp only [List.length_append]; omega)
  have second := List.append_inj first.1 (by simp only [List.length_append]; omega)
  have third := List.append_inj second.1 (by omega)
  simp only [Context.mk.injEq]
  exact ⟨pairs_ext locals locals' localKeys third.1,
    frames_ext callers callers' callerKeys third.2, second.2, first.2, nextSame⟩

/-! ## The scan of one value -/

/-- What one rewrite result states about its input. -/
def Outcome (enter : Bool) (edit : Edit A) (test : Value A → Bool) (value : Value A)
    (result : Value A × List (Value A)) : Prop :=
  result.2.length = hits enter test value ∧ (result.2 = [] → result.1 = value) ∧
    ∀ found, result.2 = [found] → ∃ (hole : Hole A) (old new : Value A), hole.Within enter ∧
      value = hole.plug old ∧ edit old = some (new, found) ∧ result.1 = hole.plug new

/-- What the rewrite results of a list state about the list. -/
def ListOutcome (enter : Bool) (edit : Edit A) (test : Value A → Bool) (values : List (Value A))
    (results : List (Value A × List (Value A))) : Prop :=
  (results.map Prod.snd).flatten.length = hitsList enter test values ∧
    ((results.map Prod.snd).flatten = [] → results.map Prod.fst = values) ∧
    ∀ found, (results.map Prod.snd).flatten = [found] →
      ∃ (pre post : List (Value A)) (hole : Hole A) (old new : Value A), hole.Within enter ∧
        values = pre ++ hole.plug old :: post ∧ edit old = some (new, found) ∧
        results.map Prod.fst = pre ++ hole.plug new :: post

private theorem mapM_cons_eq_some {α β : Type} (f : α → Option β) (head : α) (rest : List α)
    (results : List β) (mapped : (head :: rest).mapM f = some results) :
    ∃ first others, f head = some first ∧ rest.mapM f = some others ∧ results = first :: others := by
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

private theorem mapM_length {α β : Type} (f : α → Option β) :
    ∀ (list : List α) (results : List β), list.mapM f = some results →
      results.length = list.length
  | [], results, mapped => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
      subst mapped
      rfl
  | head :: rest, results, mapped => by
      obtain ⟨first, others, -, tail, rfl⟩ := mapM_cons_eq_some f head rest results mapped
      simp [mapM_length f rest others tail]

private theorem listOutcome_of_mapM {enter : Bool} {edit : Edit A} {test : Value A → Bool}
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
      obtain ⟨first, others, head, tail, rfl⟩ := mapM_cons_eq_some f value rest results mapped
      obtain ⟨length, unchanged, located⟩ := single value first head
      obtain ⟨lengths, unchangedList, locatedList⟩ :=
        listOutcome_of_mapM f single rest others tail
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
          · rw [split]
            rfl
          · simp only [List.map_cons, unchanged none, replaced]
            rfl
        · obtain ⟨hole, old, new, within, split, edited, replaced⟩ := located found here
          refine ⟨[], rest, hole, old, new, within, ?_, edited, ?_⟩
          · rw [split]
            rfl
          · simp only [List.map_cons, replaced, unchangedList none]
            rfl

/-- The scan of one value: every successful rewrite is described by its outcome. -/
theorem outcome_of_rewrite {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (consistent : ∀ value, (edit value).isSome = test value) :
    ∀ (fuel : Nat) (value : Value A) (result : Value A × List (Value A)),
      rewrite enter edit fuel value = some result → Outcome enter edit test value result
  | 0, _, _, rewritten => by simp [rewrite] at rewritten
  | fuel + 1, value, result, rewritten => by
      cases edited : edit value with
      | some pair =>
          obtain ⟨replacement, found⟩ := pair
          have matched : test value = true := by rw [← consistent, edited]; rfl
          simp only [rewrite, edited, Option.some.injEq] at rewritten
          subst rewritten
          refine ⟨by simp [hits_of_test matched], fun none => by simp at none, ?_⟩
          intro found' same
          simp only [List.cons.injEq, and_true] at same
          subst same
          exact ⟨.here, value, replacement, trivial, rfl, edited, rfl⟩
      | none =>
          have miss : test value = false := by
            rw [← consistent, edited]
            rfl
          cases value with
          | record declaration fields =>
              simp only [rewrite, edited, Option.bind_eq_bind, Option.pure_def] at rewritten
              cases mapped : fields.mapM (rewrite enter edit fuel) with
              | none => simp [mapped] at rewritten
              | some changed =>
                  simp only [mapped, Option.bind_some, Option.some.injEq] at rewritten
                  subst rewritten
                  obtain ⟨length, unchanged, located⟩ := listOutcome_of_mapM
                    (rewrite enter edit fuel) (outcome_of_rewrite consistent fuel) fields changed
                    mapped
                  refine ⟨by rw [hits_record miss]; exact length, ?_, ?_⟩
                  · intro empty
                    simp only [unchanged empty]
                  · intro found single
                    obtain ⟨pre, post, hole, old, new, within, split, edit_old, replaced⟩ :=
                      located found single
                    refine ⟨.field declaration pre hole post, old, new, within, ?_, edit_old, ?_⟩
                    · simp only [Hole.plug, split]
                    · simp only [Hole.plug, replaced]
          | mutable id child =>
              cases enter with
              | false =>
                  simp only [rewrite, edited, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
                    Option.some.injEq] at rewritten
                  subst rewritten
                  refine ⟨by simp [hits_mutable miss], fun _ => rfl, fun found none => ?_⟩
                  simp at none
              | true =>
                  simp only [rewrite, edited, ↓reduceIte, Option.bind_eq_bind,
                    Option.pure_def] at rewritten
                  cases inner : rewrite true edit fuel child with
                  | none => simp [inner] at rewritten
                  | some pair =>
                      simp only [inner, Option.bind_some, Option.some.injEq] at rewritten
                      subst rewritten
                      obtain ⟨length, unchanged, located⟩ :=
                        outcome_of_rewrite consistent fuel child pair inner
                      refine ⟨by rw [hits_mutable miss, if_pos rfl]; exact length, ?_, ?_⟩
                      · intro empty
                        simp only [unchanged empty]
                      · intro found single
                        obtain ⟨hole, old, new, within, split, edit_old, replaced⟩ :=
                          located found single
                        refine ⟨.content id hole, old, new, ⟨rfl, within⟩, ?_, edit_old, ?_⟩
                        · simp only [Hole.plug, split]
                        · simp only [Hole.plug, replaced]
          | bottom | atom _ | reserved _ | loan _ | shared _ _ =>
              simp only [rewrite, edited, Option.pure_def, Option.some.injEq] at rewritten
              subst rewritten
              refine ⟨by simp [hits, miss], fun _ => rfl, fun found none => ?_⟩
              simp at none

/-- A value with no scanned match and enough fuel is returned unchanged. -/
theorem rewrite_of_hits_zero {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (consistent : ∀ value, (edit value).isSome = test value) :
    ∀ (fuel : Nat) (value : Value A), hits enter test value = 0 → depth value < fuel →
      rewrite enter edit fuel value = some (value, [])
  | 0, _, _, shallow => absurd shallow (Nat.not_lt_zero _)
  | fuel + 1, value, zero, shallow => by
      have miss : test value = false := by
        cases matched : test value
        · rfl
        · rw [hits_of_test matched] at zero
          exact absurd zero (by decide)
      have unedited : edit value = none := by
        have same := consistent value
        rw [miss] at same
        exact Option.not_isSome_iff_eq_none.mp (by simp [same])
      cases value with
      | record declaration fields =>
          rw [hits_record miss] at zero
          have mapAll : ∀ list : List (Value A), hitsList enter test list = 0 →
              depthList list < fuel →
              list.mapM (rewrite enter edit fuel) = some (list.map fun v => (v, [])) := by
            intro list
            induction list with
            | nil => intro _ _; rfl
            | cons head rest induction =>
                intro zero shallow
                simp only [hitsList] at zero
                simp only [depthList] at shallow
                rw [List.mapM_cons, rewrite_of_hits_zero consistent fuel head (by omega)
                  (by omega), induction (by omega) (by omega)]
                rfl
          simp only [depth] at shallow
          simp only [rewrite, unedited, Option.bind_eq_bind, mapAll fields zero (by omega),
            Option.bind_some, Option.pure_def, Option.some.injEq]
          simp [Function.comp_def]
      | mutable id child =>
          rw [hits_mutable miss] at zero
          cases enter with
          | false => simp [rewrite, unedited]
          | true =>
              simp only [if_pos] at zero
              simp only [depth] at shallow
              simp [rewrite, unedited, rewrite_of_hits_zero consistent fuel child zero (by omega)]
      | bottom | atom _ | reserved _ | loan _ | shared _ _ => simp [rewrite, unedited]

private theorem mapM_of_hits_zero {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (consistent : ∀ value, (edit value).isSome = test value) (fuel : Nat) :
    ∀ list : List (Value A), hitsList enter test list = 0 → (∀ v ∈ list, depth v < fuel) →
      list.mapM (rewrite enter edit fuel) = some (list.map fun v => (v, []))
  | [], _, _ => rfl
  | head :: rest, zero, shallow => by
      simp only [hitsList] at zero
      rw [List.mapM_cons, rewrite_of_hits_zero consistent fuel head (by omega)
        (shallow head (List.mem_cons_self ..)),
        mapM_of_hits_zero consistent fuel rest (by omega)
          (fun v member => shallow v (List.mem_cons_of_mem _ member))]
      rfl

private theorem flatten_map_nil {α β : Type} (list : List α) :
    (list.map fun _ => ([] : List β)).flatten = [] := by
  simp

/-- A value with exactly one scanned match, at a hole whose frames miss, rewrites at that hole. -/
theorem rewrite_plug {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (consistent : ∀ value, (edit value).isSome = test value) (miss : FramesMiss enter test)
    {old new found : Value A} (edited : edit old = some (new, found)) :
    ∀ (hole : Hole A) (fuel : Nat), hole.Within enter →
      hits enter test (hole.plug old) = 1 → depth (hole.plug old) < fuel →
      rewrite enter edit fuel (hole.plug old) = some (hole.plug new, [found])
  | _, 0, _, _, shallow => absurd shallow (Nat.not_lt_zero _)
  | .here, fuel + 1, _, _, _ => by simp [Hole.plug, rewrite, edited]
  | .field declaration before hole after, fuel + 1, within, one, shallow => by
      have matched : test old = true := by rw [← consistent, edited]; rfl
      have unedited : edit (.record declaration (before ++ hole.plug old :: after)) = none := by
        have same := consistent (.record declaration (before ++ hole.plug old :: after))
        rw [miss.1] at same
        exact Option.not_isSome_iff_eq_none.mp (by simp [same])
      have inner := hits_plug miss old hole within
      rw [hits_of_test matched] at inner
      simp only [Hole.plug] at one shallow ⊢
      rw [hits_record (miss.1 _ _), hitsList_append, hitsList] at one
      simp only [depth, depthList_append, depthList] at shallow
      have beside : hitsList enter test before = 0 ∧ hitsList enter test after = 0 ∧
          hits enter test (hole.plug old) = 1 :=
        ⟨by omega, by omega, by omega⟩
      have deep : ∀ v ∈ before ++ after, depth v < fuel := by
        intro v member
        rcases List.mem_append.mp member with member | member
        · have := depth_le_depthList member
          omega
        · have := depth_le_depthList member
          omega
      rw [rewrite.eq_2]
      simp only [unedited, List.mapM_append, List.mapM_cons,
        mapM_of_hits_zero consistent fuel before beside.1
          (fun v member => deep v (List.mem_append_left _ member)),
        mapM_of_hits_zero consistent fuel after beside.2.1
          (fun v member => deep v (List.mem_append_right _ member)),
        rewrite_plug consistent miss edited hole fuel within beside.2.2 (by omega),
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      simp [Function.comp_def, flatten_map_nil]
  | .content id hole, fuel + 1, within, one, shallow => by
      obtain ⟨enter_true, within⟩ := within
      subst enter_true
      have unedited : edit (.mutable id (hole.plug old)) = none := by
        have same := consistent (.mutable id (hole.plug old))
        rw [miss.2 rfl] at same
        exact Option.not_isSome_iff_eq_none.mp (by simp [same])
      simp only [Hole.plug] at one shallow ⊢
      rw [hits_mutable (miss.2 rfl _ _), if_pos rfl] at one
      simp only [depth] at shallow
      simp [rewrite, unedited, rewrite_plug consistent miss edited hole fuel within one (by omega)]

/-! ## The scan of a context -/

private theorem mapM_append_eq_some {α β : Type} (f : α → Option β) (first second : List α)
    (results : List β) :
    (first ++ second).mapM f = some results ↔
      ∃ left right, first.mapM f = some left ∧ second.mapM f = some right ∧
        results = left ++ right := by
  rw [List.mapM_append]
  cases h : first.mapM f with
  | none => simp
  | some left =>
      cases h' : second.mapM f with
      | none => simp
      | some right =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
          constructor
          · intro same
            exact ⟨left, right, rfl, rfl, same.symm⟩
          · rintro ⟨left', right', same, same', rfl⟩
            cases same
            cases same'
            rfl

theorem rewriteLocals_cons_bind (enter : Bool) (edit : Edit A) (key : Nat) (value : Value A)
    (rest : Locals A) :
    rewriteLocals enter edit ((key, value) :: rest) =
      (rewrite enter edit 64 value).bind (fun result =>
        (rewriteLocals enter edit rest).map (fun tail =>
          ((key, result.1) :: tail.1, result.2 ++ tail.2))) := by
  unfold rewriteLocals
  simp only [List.mapM_cons]
  cases rewrite enter edit 64 value with
  | none => rfl
  | some result =>
    cases rest.mapM (fun x => match x with | (key, value) => do
        let (next, found) ← rewrite enter edit 64 value; pure ((key, next), found)) with
    | none => simp
    | some changed => simp

/-- A frame rewrites as the list of its values: keys stay, values are replaced in order. -/
theorem rewriteLocals_eq_some_iff (enter : Bool) (edit : Edit A) :
    ∀ (locals locals' : Locals A) (found : List (Value A)),
      rewriteLocals enter edit locals = some (locals', found) ↔
        ∃ results, (locals.map Prod.snd).mapM (rewrite enter edit 64) = some results ∧
          locals' = (locals.map Prod.fst).zip (results.map Prod.fst) ∧
          found = (results.map Prod.snd).flatten
  | [], locals', found => by
      have nil : rewriteLocals enter edit ([] : Locals A) = some ([], []) := rfl
      rw [nil]
      simp only [List.map_nil, List.mapM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, rfl, rfl⟩
      · rintro ⟨results, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  | (key, value) :: rest, locals', found => by
      rw [rewriteLocals_cons_bind]
      cases head : rewrite enter edit 64 value with
      | none =>
          simp only [Option.bind_none, reduceCtorEq, false_iff, List.map_cons, List.mapM_cons,
            head]
          rintro ⟨results, mapped, -⟩
          simp at mapped
      | some first =>
          simp only [Option.bind_some, List.map_cons, List.mapM_cons, head]
          cases tail : rewriteLocals enter edit rest with
          | none =>
              simp only [Option.map_none, reduceCtorEq, false_iff]
              rintro ⟨results, mapped, -⟩
              cases mapped' : (rest.map Prod.snd).mapM (rewrite enter edit 64) with
              | none => simp [mapped'] at mapped
              | some others =>
                  have := (rewriteLocals_eq_some_iff enter edit rest
                    ((rest.map Prod.fst).zip (others.map Prod.fst))
                    (others.map Prod.snd).flatten).mpr ⟨others, mapped', rfl, rfl⟩
                  rw [tail] at this
                  exact absurd this (by simp)
          | some pair =>
              obtain ⟨locals'', found''⟩ := pair
              obtain ⟨others, mapped, rfl, rfl⟩ :=
                (rewriteLocals_eq_some_iff enter edit rest locals'' found'').mp tail
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, mapped,
                Option.bind_eq_bind, Option.bind_some, Option.pure_def]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨first :: others, rfl, rfl, rfl⟩
              · rintro ⟨results, same, rfl, rfl⟩
                cases same
                exact ⟨rfl, rfl⟩

private theorem zip_keys {α β γ : Type} (keys : List α) (results : List γ)
    (length : results.length = keys.length) (f : γ → β) :
    ((keys.zip (results.map f)).map Prod.fst = keys) ∧
      ((keys.zip (results.map f)).map Prod.snd = results.map f) :=
  ⟨List.map_fst_zip (by simp [length]), List.map_snd_zip (by simp [length])⟩

/-- Caller frames rewrite as the list of their values. -/
theorem callers_sound (enter : Bool) (edit : Edit A) :
    ∀ (callers : List (Locals A)) (changed : List (Locals A × List (Value A))),
      callers.mapM (rewriteLocals enter edit) = some changed →
      ∃ results, (callers.flatten.map Prod.snd).mapM (rewrite enter edit 64) = some results ∧
        (changed.map Prod.snd).flatten = (results.map Prod.snd).flatten ∧
        (changed.map Prod.fst).map (·.map Prod.fst) = callers.map (·.map Prod.fst) ∧
        (changed.map Prod.fst).flatten.map Prod.snd = results.map Prod.fst
  | [], changed, mapped => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
      subst mapped
      exact ⟨[], rfl, rfl, rfl, rfl⟩
  | frame :: rest, changed, mapped => by
      obtain ⟨first, others, head, tail, rfl⟩ := mapM_cons_eq_some _ frame rest changed mapped
      obtain ⟨frameResults, frameMapped, frameLocals, frameFound⟩ :=
        (rewriteLocals_eq_some_iff enter edit frame first.1 first.2).mp head
      obtain ⟨restResults, restMapped, restFound, restKeys, restEntries⟩ :=
        callers_sound enter edit rest others tail
      have length := mapM_length _ _ _ frameMapped
      simp only [List.length_map] at length
      obtain ⟨keys, entries⟩ := zip_keys (frame.map Prod.fst) frameResults
        (by simp [length]) Prod.fst
      refine ⟨frameResults ++ restResults, ?_, ?_, ?_, ?_⟩
      · rw [List.flatten_cons, List.map_append]
        exact (mapM_append_eq_some _ _ _ _).mpr ⟨_, _, frameMapped, restMapped, rfl⟩
      · simp only [List.map_cons, List.flatten_cons, frameFound, restFound, List.map_append,
          List.flatten_append]
      · simp only [List.map_cons, restKeys, frameLocals, keys]
      · simp only [List.map_cons, List.flatten_cons, List.map_append, frameLocals, entries,
          restEntries]

/-- Rewrite results of the caller values come from rewrites of the caller frames. -/
theorem callers_complete (enter : Bool) (edit : Edit A) :
    ∀ (callers : List (Locals A)) (results : List (Value A × List (Value A))),
      (callers.flatten.map Prod.snd).mapM (rewrite enter edit 64) = some results →
      ∃ changed, callers.mapM (rewriteLocals enter edit) = some changed ∧
        (changed.map Prod.snd).flatten = (results.map Prod.snd).flatten ∧
        (changed.map Prod.fst).map (·.map Prod.fst) = callers.map (·.map Prod.fst) ∧
        (changed.map Prod.fst).flatten.map Prod.snd = results.map Prod.fst
  | [], results, mapped => by
      simp only [List.flatten_nil, List.map_nil, List.mapM_nil, Option.pure_def,
        Option.some.injEq] at mapped
      subst mapped
      exact ⟨[], rfl, rfl, rfl, rfl⟩
  | frame :: rest, results, mapped => by
      rw [List.flatten_cons, List.map_append] at mapped
      obtain ⟨frameResults, restResults, frameMapped, restMapped, rfl⟩ :=
        (mapM_append_eq_some _ _ _ _).mp mapped
      obtain ⟨others, tail, restFound, restKeys, restEntries⟩ :=
        callers_complete enter edit rest restResults restMapped
      have head := (rewriteLocals_eq_some_iff enter edit frame
        ((frame.map Prod.fst).zip (frameResults.map Prod.fst))
        (frameResults.map Prod.snd).flatten).mpr ⟨frameResults, frameMapped, rfl, rfl⟩
      have length := mapM_length _ _ _ frameMapped
      simp only [List.length_map] at length
      obtain ⟨keys, entries⟩ := zip_keys (frame.map Prod.fst) frameResults
        (by simp [length]) Prod.fst
      refine ⟨((frame.map Prod.fst).zip (frameResults.map Prod.fst),
        (frameResults.map Prod.snd).flatten) :: others, ?_, ?_, ?_, ?_⟩
      · rw [List.mapM_cons, head, tail]
        rfl
      · simp only [List.map_cons, List.flatten_cons, restFound, List.map_append,
          List.flatten_append]
      · simp only [List.map_cons, restKeys, keys]
      · simp only [List.map_cons, List.flatten_cons, List.map_append, entries, restEntries]

private theorem singleton_match {B : Type} (found : List (Value A)) (rebuilt : B)
    (value : Value A) (result : B) :
    (match found with
      | [item] => some (item, rebuilt)
      | _ => none) = some (value, result) ↔ found = [value] ∧ result = rebuilt := by
  match found with
  | [] => simp
  | [item] =>
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  | _ :: _ :: _ => simp

/-- The unique rewrite of a context as its four component scans. -/
theorem rewriteUnique_eq_some_iff (enter : Bool) (edit : Edit A) (context : Context A)
    (value : Value A) (next : Context A) :
    rewriteUnique enter edit context = some (value, next) ↔
      ∃ locals callers dummies roots,
        rewriteLocals enter edit context.locals = some locals ∧
        context.callers.mapM (rewriteLocals enter edit) = some callers ∧
        context.dummies.mapM (rewrite enter edit 64) = some dummies ∧
        context.roots.mapM (rewrite enter edit 64) = some roots ∧
        locals.2 ++ (callers.map Prod.snd).flatten ++ (dummies.map Prod.snd).flatten ++
          (roots.map Prod.snd).flatten = [value] ∧
        next = { context with
          locals := locals.1
          callers := callers.map Prod.fst
          dummies := dummies.map Prod.fst
          roots := roots.map Prod.fst } := by
  unfold rewriteUnique
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def]
  constructor
  · rintro ⟨locals, hl, callers, hc, dummies, hd, roots, hr, rest⟩
    obtain ⟨found, rebuilt⟩ := (singleton_match _ _ value next).mp rest
    exact ⟨locals, callers, dummies, roots, hl, hc, hd, hr, found, rebuilt⟩
  · rintro ⟨locals, callers, dummies, roots, hl, hc, hd, hr, found, rebuilt⟩
    exact ⟨locals, hl, callers, hc, dummies, hd, roots, hr,
      (singleton_match _ _ value next).mpr ⟨found, rebuilt⟩⟩

/-- A successful unique rewrite is the scan of the context value list. -/
theorem rewriteUnique_sound {enter : Bool} {edit : Edit A} {context next : Context A}
    {value : Value A} (rewritten : rewriteUnique enter edit context = some (value, next)) :
    ∃ results, (values context).mapM (rewrite enter edit 64) = some results ∧
      (results.map Prod.snd).flatten = [value] ∧ shape next = shape context ∧
      values next = results.map Prod.fst := by
  obtain ⟨locals, callers, dummies, roots, hl, hc, hd, hr, found, rfl⟩ :=
    (rewriteUnique_eq_some_iff enter edit context value next).mp rewritten
  obtain ⟨localResults, localMapped, localSame, localFound⟩ :=
    (rewriteLocals_eq_some_iff enter edit context.locals locals.1 locals.2).mp hl
  obtain ⟨callerResults, callerMapped, callerFound, callerKeys, callerEntries⟩ :=
    callers_sound enter edit context.callers callers hc
  have localLength := mapM_length _ _ _ localMapped
  simp only [List.length_map] at localLength
  obtain ⟨keys, entries⟩ := zip_keys (context.locals.map Prod.fst) localResults (by simp [localLength]) Prod.fst
  refine ⟨localResults ++ callerResults ++ dummies ++ roots, ?_, ?_, ?_, ?_⟩
  · simp only [values]
    refine (mapM_append_eq_some _ _ _ _).mpr ⟨_, _, ?_, hr, rfl⟩
    refine (mapM_append_eq_some _ _ _ _).mpr ⟨_, _, ?_, hd, rfl⟩
    exact (mapM_append_eq_some _ _ _ _).mpr ⟨_, _, localMapped, callerMapped, rfl⟩
  · rw [← found, localFound, callerFound]
    simp only [List.map_append, List.flatten_append]
  · simp only [shape, localSame, keys, callerKeys, List.length_map,
      mapM_length _ _ _ hd, mapM_length _ _ _ hr]
  · simp only [values, localSame, entries, callerEntries, List.map_append]

/-- A scan of the context value list with one found node is a successful unique rewrite. -/
theorem rewriteUnique_complete {enter : Bool} {edit : Edit A} {context : Context A}
    {value : Value A} {results : List (Value A × List (Value A))}
    (mapped : (values context).mapM (rewrite enter edit 64) = some results)
    (found : (results.map Prod.snd).flatten = [value]) :
    ∃ next, rewriteUnique enter edit context = some (value, next) ∧
      shape next = shape context ∧ values next = results.map Prod.fst := by
  simp only [values] at mapped
  obtain ⟨front, roots, front_mapped, hr, rfl⟩ := (mapM_append_eq_some _ _ _ _).mp mapped
  obtain ⟨front', dummies, front_mapped', hd, rfl⟩ :=
    (mapM_append_eq_some _ _ _ _).mp front_mapped
  obtain ⟨localResults, callerResults, localMapped, callerMapped, rfl⟩ :=
    (mapM_append_eq_some _ _ _ _).mp front_mapped'
  obtain ⟨callers, hc, callerFound, callerKeys, callerEntries⟩ :=
    callers_complete enter edit context.callers callerResults callerMapped
  have hl := (rewriteLocals_eq_some_iff enter edit context.locals
    ((context.locals.map Prod.fst).zip (localResults.map Prod.fst))
    (localResults.map Prod.snd).flatten).mpr ⟨localResults, localMapped, rfl, rfl⟩
  have localLength := mapM_length _ _ _ localMapped
  simp only [List.length_map] at localLength
  obtain ⟨keys, entries⟩ := zip_keys (context.locals.map Prod.fst) localResults (by simp [localLength]) Prod.fst
  refine ⟨_, (rewriteUnique_eq_some_iff enter edit context value _).mpr
    ⟨_, callers, dummies, roots, hl, hc, hd, hr, ?_, rfl⟩, ?_, ?_⟩
  · rw [← found, callerFound]
    simp only [List.map_append, List.flatten_append]
  · simp only [shape, keys, callerKeys, List.length_map, mapM_length _ _ _ hd,
      mapM_length _ _ _ hr]
  · simp only [values, entries, callerEntries, List.map_append]

/-- A list with exactly one scanned match, at a hole whose frames miss, rewrites at that hole
and leaves every other value unchanged. -/
theorem mapM_of_split {enter : Bool} {edit : Edit A} {test : Value A → Bool}
    (consistent : ∀ value, (edit value).isSome = test value) (miss : FramesMiss enter test)
    {old new found : Value A} (edited : edit old = some (new, found)) {hole : Hole A}
    (within : hole.Within enter) {fuel : Nat} {list pre post : List (Value A)}
    (split : list = pre ++ hole.plug old :: post) (count : hitsList enter test list = 1)
    (shallow : ∀ value ∈ list, depth value < fuel) :
    list.mapM (rewrite enter edit fuel) =
      some (pre.map (fun v => (v, [])) ++ (hole.plug new, [found]) :: post.map (fun v => (v, []))) := by
  subst split
  have matched : test old = true := by rw [← consistent, edited]; rfl
  have inner := hits_plug miss old hole within
  rw [hits_of_test matched] at inner
  rw [hitsList_append, hitsList] at count
  have beside : hitsList enter test pre = 0 ∧ hitsList enter test post = 0 ∧
      hits enter test (hole.plug old) = 1 :=
    ⟨by omega, by omega, by omega⟩
  rw [List.mapM_append, List.mapM_cons,
    mapM_of_hits_zero consistent fuel pre beside.1
      (fun v member => shallow v (List.mem_append_left _ member)),
    mapM_of_hits_zero consistent fuel post beside.2.1
      (fun v member => shallow v (List.mem_append_right _ (List.mem_cons_of_mem _ member))),
    rewrite_plug consistent miss edited hole fuel within beside.2.2
      (shallow _ (List.mem_append_right _ (List.mem_cons_self ..)))]
  rfl

private theorem split_results (pre post : List (Value A)) (value : Value A)
    (found : List (Value A)) :
    ((pre.map (fun v => (v, ([] : List (Value A)))) ++ (value, found) ::
        post.map (fun v => (v, ([] : List (Value A))))).map Prod.snd).flatten = found ∧
      (pre.map (fun v => (v, ([] : List (Value A)))) ++ (value, found) ::
        post.map (fun v => (v, ([] : List (Value A))))).map Prod.fst = pre ++ value :: post := by
  constructor
  · simp [Function.comp_def, flatten_map_nil]
  · simp [Function.comp_def]

/-- Every hole stays within the scan that enters borrow contents. -/
theorem Hole.within_true : ∀ hole : Hole A, hole.Within true
  | .here => trivial
  | .field _ _ hole _ => hole.within_true
  | .content _ hole => ⟨rfl, hole.within_true⟩

/-! ## One restoration step -/

/-- An active mutable borrow with the identity `id`. -/
def isBorrow (id : LoanId) : Value A → Bool
  | .mutable found _ => decide (found = id)
  | _ => false

/-- A loan with the identity `id`. -/
def isLoan (id : LoanId) : Value A → Bool
  | .loan found => decide (found = id)
  | _ => false

/-- The first edit of `endBorrow`: the borrow becomes `bottom`, and its content is found. -/
def borrowEdit (id : LoanId) : Edit A := fun value => match value with
  | .mutable found child => if found = id then some (.bottom, child) else none
  | _ => none

/-- The second edit of `endBorrow`: the loan becomes the restored value. -/
def loanEdit (id : LoanId) (restored : Value A) : Edit A := fun old => match old with
  | .loan found => if found = id then some (restored, old) else none
  | _ => none

theorem borrowEdit_isSome (id : LoanId) (value : Value A) :
    (borrowEdit id value).isSome = isBorrow id value := by
  cases value with
  | mutable found child =>
      by_cases same : found = id <;> simp [borrowEdit, isBorrow, same]
  | _ => rfl

theorem loanEdit_isSome (id : LoanId) (restored value : Value A) :
    (loanEdit id restored value).isSome = isLoan id value := by
  cases value with
  | loan found =>
      by_cases same : found = id <;> simp [loanEdit, isLoan, same]
  | _ => rfl

theorem borrowEdit_eq_some {id : LoanId} {old new found : Value A}
    (edited : borrowEdit id old = some (new, found)) : old = .mutable id found ∧ new = .bottom := by
  cases old with
  | mutable found' child =>
      by_cases same : found' = id
      · subst same
        simp only [borrowEdit, ite_true, Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        exact ⟨rfl, rfl⟩
      · simp [borrowEdit, same] at edited
  | _ => simp [borrowEdit] at edited

theorem loanEdit_eq_some {id : LoanId} {restored old new found : Value A}
    (edited : loanEdit id restored old = some (new, found)) :
    old = .loan id ∧ new = restored ∧ found = .loan id := by
  cases old with
  | loan found' =>
      by_cases same : found' = id
      · subst same
        simp only [loanEdit, ite_true, Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        exact ⟨rfl, rfl, rfl⟩
      · simp [loanEdit, same] at edited
  | _ => simp [loanEdit] at edited

theorem borrow_framesMiss (id : LoanId) : FramesMiss false (isBorrow (A := A) id) :=
  ⟨fun _ _ => rfl, fun absurdity => absurd absurdity (by decide)⟩

theorem loan_framesMiss (id : LoanId) : FramesMiss true (isLoan (A := A) id) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The interpreter's clean check on a restored value: within its scan bound, no loan, shared
loan, bottom or reservation. -/
def Clean (value : Value A) : Prop :=
  hasLoan value = false ∧ hasBottomOrReservation value = false

/-- One restoration of the borrow `id`, as a change of context values. Outside borrow contents
exactly one `mutable id restored` exists, and it becomes `bottom`; `restored` is clean; then
exactly one `loan id` exists, and it becomes `restored`. -/
def RestoresOnce (id : LoanId) (context next : Context A) : Prop :=
  ∃ (restored : Value A) (borrowHole loanHole : Hole A) (middle : Context A),
    borrowHole.Within false ∧
    hitsList false (isBorrow id) (values context) = 1 ∧
    Replaces context middle (borrowHole.plug (.mutable id restored)) (borrowHole.plug .bottom) ∧
    Clean restored ∧
    hitsList true (isLoan id) (values middle) = 1 ∧
    Replaces middle next (loanHole.plug (.loan id)) (loanHole.plug restored)

/-- `endBorrow` as its two unique rewrites and the clean check between them. -/
theorem endBorrow_eq_some_iff_steps (id : LoanId) (context next : Context A) :
    endBorrow id context = some next ↔ ∃ restored middle found,
      rewriteUnique false (borrowEdit id) context = some (restored, middle) ∧
      Clean restored ∧
      rewriteUnique true (loanEdit id restored) middle = some (found, next) := by
  unfold endBorrow
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨restored, middle⟩, first, rest⟩
    by_cases dirty : (hasLoan restored || hasBottomOrReservation restored) = true
    · simp [dirty] at rest
    · simp only [dirty, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at rest
      obtain ⟨⟨found, next'⟩, second, same⟩ := rest
      simp only [Option.pure_def, Option.some.injEq] at same
      subst same
      exact ⟨restored, middle, found, first, Bool.or_eq_false_iff.mp (by simpa using dirty),
        second⟩
  · rintro ⟨restored, middle, found, first, clean, second⟩
    refine ⟨(restored, middle), first, ?_⟩
    have dirty : (hasLoan restored || hasBottomOrReservation restored) = false :=
      Bool.or_eq_false_iff.mpr clean
    simp only [dirty, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff]
    exact ⟨(found, next), second, rfl⟩

/-- Every successful `endBorrow` is one restoration step. -/
theorem endBorrow_restoresOnce {id : LoanId} {context next : Context A}
    (ended : endBorrow id context = some next) : RestoresOnce id context next := by
  obtain ⟨restored, middle, found, first, clean, second⟩ :=
    (endBorrow_eq_some_iff_steps id context next).mp ended
  obtain ⟨results, mapped, single, layout, entries⟩ := rewriteUnique_sound first
  obtain ⟨length, -, located⟩ := listOutcome_of_mapM (rewrite false (borrowEdit id) 64)
    (outcome_of_rewrite (borrowEdit_isSome id) 64) (values context) results mapped
  obtain ⟨pre, post, hole, old, new, within, split, edited, replaced⟩ := located restored single
  obtain ⟨rfl, rfl⟩ := borrowEdit_eq_some edited
  obtain ⟨results', mapped', single', layout', entries'⟩ := rewriteUnique_sound second
  obtain ⟨length', -, located'⟩ := listOutcome_of_mapM (rewrite true (loanEdit id restored) 64)
    (outcome_of_rewrite (loanEdit_isSome id restored) 64) (values middle) results' mapped'
  obtain ⟨pre', post', hole', old', new', -, split', edited', replaced'⟩ :=
    located' found single'
  obtain ⟨rfl, restoredSame, -⟩ := loanEdit_eq_some edited'
  rw [restoredSame] at replaced'
  refine ⟨restored, hole, hole', middle, within, ?_, ⟨layout, pre, post, split,
    entries.trans replaced⟩, clean, ?_, ⟨layout', pre', post', split', entries'.trans replaced'⟩⟩
  · rw [← length, single]
    rfl
  · rw [← length', single']
    rfl

/-- On a context whose values are below the scan bound, every restoration step is a successful
`endBorrow`. -/
theorem endBorrow_of_restoresOnce {id : LoanId} {context next : Context A}
    (shallow : ∀ value ∈ values context, depth value < 64)
    (restores : RestoresOnce id context next) : endBorrow id context = some next := by
  obtain ⟨restored, hole, hole', middle, within, count, ⟨layout, pre, post, split, entries⟩,
    clean, count', ⟨layout', pre', post', split', entries'⟩⟩ := restores
  have borrowEdited : borrowEdit id (.mutable id restored) = some (.bottom, restored) := by
    simp [borrowEdit]
  have first := mapM_of_split (borrowEdit_isSome id) (borrow_framesMiss id) borrowEdited within
    split count shallow
  obtain ⟨firstFound, firstEntries⟩ := split_results pre post (hole.plug .bottom) [restored]
  obtain ⟨middle'', rewritten, layoutM, entriesM⟩ := rewriteUnique_complete first firstFound
  have sameMiddle : middle'' = middle :=
    context_ext (layoutM.trans layout.symm) (entriesM.trans (firstEntries.trans entries.symm))
  subst sameMiddle
  have shallowMiddle : ∀ value ∈ values middle'', depth value < 64 := by
    rw [entries]
    intro value member
    rcases List.mem_append.mp member with member | member
    · exact shallow value (split ▸ List.mem_append_left _ member)
    · rcases List.mem_cons.mp member with rfl | member
      · have below := depth_plug_mono (small := (.bottom : Value A))
          (large := .mutable id restored) (by simp [depth]) hole
        have above := shallow _ (split ▸ List.mem_append_right _ (List.mem_cons_self ..))
        omega
      · exact shallow value (split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ member))
  have loanEdited : loanEdit id restored (.loan id) = some (restored, .loan id) := by
    simp [loanEdit]
  have second := mapM_of_split (loanEdit_isSome id restored) (loan_framesMiss id) loanEdited
    hole'.within_true split' count' shallowMiddle
  obtain ⟨secondFound, secondEntries⟩ := split_results pre' post' (hole'.plug restored) [.loan id]
  obtain ⟨next'', rewritten', layoutN, entriesN⟩ := rewriteUnique_complete second secondFound
  have sameNext : next'' = next :=
    context_ext (layoutN.trans layout'.symm) (entriesN.trans (secondEntries.trans entries'.symm))
  subst sameNext
  exact (endBorrow_eq_some_iff_steps id context next'').mpr
    ⟨restored, middle'', .loan id, rewritten, clean, rewritten'⟩

/-- The one-step restoration law: on a context below the scan bound, `endBorrow` succeeds exactly
on a restoration step. -/
theorem endBorrow_eq_some_iff {id : LoanId} {context next : Context A}
    (shallow : ∀ value ∈ values context, depth value < 64) :
    endBorrow id context = some next ↔ RestoresOnce id context next :=
  ⟨endBorrow_restoresOnce, endBorrow_of_restoresOnce shallow⟩

/-- Without exactly one such borrow outside borrow contents, the step is refused. -/
theorem endBorrow_eq_none_of_hits {id : LoanId} {context : Context A}
    (count : hitsList false (isBorrow id) (values context) ≠ 1) : endBorrow id context = none := by
  cases ended : endBorrow id context with
  | none => rfl
  | some next =>
      obtain ⟨_, _, _, _, _, one, _⟩ := endBorrow_restoresOnce ended
      exact absurd one count

private theorem hits_zero_of_contains {enter : Bool} {test probe : Value A → Bool}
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
          rw [hits_record miss]
          have all : ∀ list : List (Value A), (∀ child ∈ list, contains probe fuel child = false) →
              hitsList enter test list = 0 := by
            intro list
            induction list with
            | nil => intro _; rfl
            | cons head rest induction =>
                intro clean
                simp only [hitsList,
                  hits_zero_of_contains covers fuel head (clean head (List.mem_cons_self ..)),
                  induction (fun child member => clean child (List.mem_cons_of_mem _ member))]
          exact all fields (by simpa only [children] using below)
      | mutable id child =>
          rw [hits_mutable miss]
          have zero := hits_zero_of_contains (enter := enter) covers fuel child
            (below child (by simp [children]))
          cases enter <;> simp [zero]
      | bottom | atom _ | reserved _ | loan _ | shared _ _ => simp [hits, miss]

/-- A clean value holds no loan. -/
theorem hits_loan_of_clean {id : LoanId} {value : Value A} (clean : Clean value) :
    hits true (isLoan id) value = 0 := by
  unfold Clean hasLoan at clean
  exact hits_zero_of_contains (fun candidate matched => by
    cases candidate <;> simp_all [isLoan]) 64 value clean.1

/-- A restoration step creates no loan: the scanned loans of any identity do not increase. -/
theorem endBorrow_loans_le {id : LoanId} (other : LoanId) {context next : Context A}
    (ended : endBorrow id context = some next) :
    hitsList true (isLoan other) (values next) ≤ hitsList true (isLoan other) (values context) := by
  obtain ⟨restored, borrowHole, loanHole, middle, _, _, ⟨_, pre, post, split, entries⟩, clean, _,
    ⟨_, pre', post', split', entries'⟩⟩ := endBorrow_restoresOnce ended
  have plugBottom := hits_plug (loan_framesMiss other) (.bottom : Value A) borrowHole
    borrowHole.within_true
  have plugBorrow := hits_plug (loan_framesMiss other) (.mutable id restored : Value A)
    borrowHole borrowHole.within_true
  have plugLoan := hits_plug (loan_framesMiss other) (.loan id : Value A) loanHole
    loanHole.within_true
  have plugRestored := hits_plug (loan_framesMiss other) restored loanHole loanHole.within_true
  have restoredZero := hits_loan_of_clean (id := other) clean
  have bottomZero : hits true (isLoan other) (.bottom : Value A) = 0 := by simp [hits, isLoan]
  have middleLe : hitsList true (isLoan other) (values middle) ≤
      hitsList true (isLoan other) (values context) := by
    rw [entries, split, hitsList_append, hitsList, hitsList_append, hitsList]
    omega
  have nextLe : hitsList true (isLoan other) (values next) ≤
      hitsList true (isLoan other) (values middle) := by
    rw [entries', split', hitsList_append, hitsList, hitsList_append, hitsList]
    omega
  exact Nat.le_trans nextLe middleLe

/-- After `endBorrow id` no `loan id` remains in the scanned region. -/
theorem endBorrow_no_loan {id : LoanId} {context next : Context A}
    (ended : endBorrow id context = some next) : hitsList true (isLoan id) (values next) = 0 := by
  obtain ⟨restored, _, loanHole, middle, _, _, _, clean, count, ⟨_, pre, post, split, entries⟩⟩ :=
    endBorrow_restoresOnce ended
  have plugLoan := hits_plug (loan_framesMiss id) (.loan id : Value A) loanHole
    loanHole.within_true
  have plugRestored := hits_plug (loan_framesMiss id) restored loanHole loanHole.within_true
  have restoredZero := hits_loan_of_clean (id := id) clean
  have loanOne : hits true (isLoan id) (.loan id : Value A) = 1 := by simp [hits, isLoan]
  rw [split, hitsList_append, hitsList] at count
  rw [entries, hitsList_append, hitsList]
  omega

/-- Without a scanned `loan id` the step is refused. -/
theorem endBorrow_eq_none_of_no_loan {id : LoanId} {context : Context A}
    (absent : hitsList true (isLoan id) (values context) = 0) : endBorrow id context = none := by
  cases ended : endBorrow id context with
  | none => rfl
  | some next =>
      obtain ⟨restored, borrowHole, _, middle, _, _, ⟨_, pre, post, split, entries⟩, _, count,
        _⟩ := endBorrow_restoresOnce ended
      have plugBottom := hits_plug (loan_framesMiss id) (.bottom : Value A) borrowHole
        borrowHole.within_true
      have plugBorrow := hits_plug (loan_framesMiss id) (.mutable id restored : Value A)
        borrowHole borrowHole.within_true
      have bottomZero : hits true (isLoan id) (.bottom : Value A) = 0 := by simp [hits, isLoan]
      rw [split, hitsList_append, hitsList] at absent
      rw [entries, hitsList_append, hitsList] at count
      omega

/-- A restoration sequence creates no loan. -/
theorem restore_loans_le (other : LoanId) :
    ∀ (ids : List LoanId) (context next : Context A), restore ids context = some next →
      hitsList true (isLoan other) (values next) ≤ hitsList true (isLoan other) (values context)
  | [], context, next, restored => by
      simp only [restore, Option.some.injEq] at restored
      subst restored
      exact Nat.le_refl _
  | id :: rest, context, next, restored => by
      simp only [restore, Option.bind_eq_bind, Option.bind_eq_some_iff] at restored
      obtain ⟨middle, ended, tail⟩ := restored
      exact Nat.le_trans (restore_loans_le other rest middle next tail)
        (endBorrow_loans_le other ended)

/-- A consumed restoration is refused: after a restoration list that starts with `id`,
`endBorrow id` is refused. -/
theorem restore_consumed {id : LoanId} {rest : List LoanId} {context next : Context A}
    (restored : restore (id :: rest) context = some next) : endBorrow id next = none := by
  simp only [restore, Option.bind_eq_bind, Option.bind_eq_some_iff] at restored
  obtain ⟨middle, ended, tail⟩ := restored
  apply endBorrow_eq_none_of_no_loan
  have below := restore_loans_le id rest middle next tail
  rw [endBorrow_no_loan ended] at below
  omega

/-- The immediate case: a second `endBorrow id` is refused. -/
theorem endBorrow_consumed {id : LoanId} {context next : Context A}
    (ended : endBorrow id context = some next) : endBorrow id next = none :=
  endBorrow_eq_none_of_no_loan (endBorrow_no_loan ended)

/-! ## Controls -/

/-- One cell lent to one borrow in a local. -/
def lentCell (value : A) : Context A :=
  { locals := [(1, .mutable ⟨0⟩ (.atom value))], callers := [], dummies := [],
    roots := [.loan ⟨0⟩], next := 1 }

/-- The cell after restoration: the local is `bottom` and the root holds the value. -/
def restoredCell (value : A) : Context A :=
  { locals := [(1, .bottom)], callers := [], dummies := [], roots := [.atom value], next := 1 }

/-- The law applies to the one-cell context. -/
theorem lentCell_restoresOnce (value : A) :
    RestoresOnce ⟨0⟩ (lentCell value) (restoredCell value) :=
  endBorrow_restoresOnce rfl

/-- Two borrows with one identity outside borrow contents: the law refuses the step without
running it. -/
theorem duplicate_borrow_refused (value : A) :
    endBorrow ⟨0⟩ { lentCell value with
      locals := [(1, .mutable ⟨0⟩ (.atom value)), (2, .mutable ⟨0⟩ (.atom value))] } = none :=
  endBorrow_eq_none_of_hits (by
    intro one
    have two : hitsList false (isBorrow ⟨0⟩) (values { lentCell value with
        locals := [(1, .mutable ⟨0⟩ (.atom value)), (2, .mutable ⟨0⟩ (.atom value))] }) = 2 := rfl
    omega)

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole.plug' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole.plug

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole.Within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole.Within

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hits

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hitsList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hitsList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole.beside' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole.beside

/-- info: 'Minerva.Verification.Issy.BorrowLoans.depth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.depth

/-- info: 'Minerva.Verification.Issy.BorrowLoans.depthList' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.depthList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.FramesMiss' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.FramesMiss

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hitsList_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hitsList_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hits_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hits_plug

/-- info: 'Minerva.Verification.Issy.BorrowLoans.depthList_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.depthList_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.depth_plug_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.depth_plug_mono

/-- info: 'Minerva.Verification.Issy.BorrowLoans.shape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.shape

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Replaces' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Replaces

/-- info: 'Minerva.Verification.Issy.BorrowLoans.context_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.context_ext

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Outcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Outcome

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ListOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ListOutcome

/-- info: 'Minerva.Verification.Issy.BorrowLoans.outcome_of_rewrite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.outcome_of_rewrite

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_of_hits_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_of_hits_zero

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_plug' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_plug

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteLocals_cons_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteLocals_cons_bind

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteLocals_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteLocals_eq_some_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callers_sound

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callers_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callers_complete

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_eq_some_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_sound

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_complete

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mapM_of_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mapM_of_split

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Hole.within_true' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Hole.within_true

/-- info: 'Minerva.Verification.Issy.BorrowLoans.isBorrow' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.isBorrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.isLoan' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.isLoan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowEdit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowEdit

/-- info: 'Minerva.Verification.Issy.BorrowLoans.loanEdit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.loanEdit

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowEdit_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowEdit_isSome

/-- info: 'Minerva.Verification.Issy.BorrowLoans.loanEdit_isSome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.loanEdit_isSome

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrowEdit_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrowEdit_eq_some

/-- info: 'Minerva.Verification.Issy.BorrowLoans.loanEdit_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.loanEdit_eq_some

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_framesMiss' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_framesMiss

/-- info: 'Minerva.Verification.Issy.BorrowLoans.loan_framesMiss' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.loan_framesMiss

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Clean' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Clean

/-- info: 'Minerva.Verification.Issy.BorrowLoans.RestoresOnce' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.RestoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_some_iff_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_some_iff_steps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_restoresOnce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_of_restoresOnce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_of_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_some_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_none_of_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_none_of_hits

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hits_loan_of_clean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hits_loan_of_clean

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_loans_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_loans_le

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_no_loan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_no_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_none_of_no_loan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_eq_none_of_no_loan

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restore_loans_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restore_loans_le

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restore_consumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restore_consumed

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_consumed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_consumed

/-- info: 'Minerva.Verification.Issy.BorrowLoans.lentCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.lentCell

/-- info: 'Minerva.Verification.Issy.BorrowLoans.restoredCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.restoredCell

/-- info: 'Minerva.Verification.Issy.BorrowLoans.lentCell_restoresOnce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.lentCell_restoresOnce

/-- info: 'Minerva.Verification.Issy.BorrowLoans.duplicate_borrow_refused' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.duplicate_borrow_refused
