import Minerva.Verification.Issy.BorrowLoans

/-! Raw loan-id provenance through successful interpreter steps.

`ids` lists the loan ids of a value structurally, at every depth, with no fuel; `hasId` of
`BorrowLoans` searches to fuel 64 and answers `true` when the fuel runs out. `contextIds` lists
the ids of `values`: locals, caller locals, dummies and roots.

A successful `borrow` advances `next` by one (`borrow_next`), and every id after it is an id
before or `⟨context.next⟩` (`borrow_ids`). `StorageLive` and `StorageDead` add no id and keep
`next` (`live_ids`, `dead_ids`). A call runs an arbitrary `calls` oracle that may set `next`.
`MintsAbove calls` is the stated hypothesis: `next` does not decrease, and every id that a call
returns or leaves is an id of its input or has an index in `[input.next, output.next)`. Under
it, `call_ids`, `step_ids` and `run_ids` give the same range law. `fresh` mints `⟨next⟩` only
when no value holds it (`fresh_not_mem`); `hasId` is sound for that check (`hasId_of_mem`).

Boundary: ids are unique among the live values at each mint, not along a run. Nothing here
states that `next` is above every id of a context, so a later mint can reuse an id that left
the values. `call` is covered only under `MintsAbove`; the interpreter does not prove it.
`LoanId`, `fresh` and `hasId` are unchanged. This is the interpreter half of the adapter bridge
(O13); the per-history map to mint-event tokens is not stated.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

mutual
/-- The loan identities that a value holds, at every depth. -/
def ids : Value A → List LoanId
  | .record _ fields => idsList fields
  | .mutable id value => id :: ids value
  | .reserved id => [id]
  | .loan id => [id]
  | .shared id value => id :: ids value
  | .bottom | .atom _ => []

/-- The loan identities of a list of values. -/
def idsList : List (Value A) → List LoanId
  | [] => []
  | value :: rest => ids value ++ idsList rest
end

/-- An id of a list of values is an id of one of its values. -/
theorem mem_idsList {x : LoanId} : ∀ {values : List (Value A)},
    x ∈ idsList values ↔ ∃ value ∈ values, x ∈ ids value
  | [] => by simp [idsList]
  | value :: rest => by
      simp only [idsList, List.mem_append, List.mem_cons, exists_eq_or_imp, mem_idsList]

/-- The loan identities of all values of a context. -/
def contextIds (context : Context A) : List LoanId := idsList (values context)

/-- An id of a context is an id of one of its values. -/
theorem mem_contextIds {x : LoanId} {context : Context A} :
    x ∈ contextIds context ↔ ∃ value ∈ values context, x ∈ ids value :=
  mem_idsList

/-- Every result of a successful `mapM` comes from one input. -/
theorem exists_of_mapM_eq_some {α β : Type} (f : α → Option β) :
    ∀ (list : List α) (results : List β), list.mapM f = some results →
      ∀ b ∈ results, ∃ a ∈ list, f a = some b
  | [], results, mapped => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at mapped
      subst mapped
      simp
  | head :: rest, results, mapped => by
      rw [List.mapM_cons] at mapped
      cases first : f head with
      | none => simp [first] at mapped
      | some b =>
          cases others : rest.mapM f with
          | none => simp [first, others] at mapped
          | some bs =>
              simp only [first, others, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
                Option.some.injEq] at mapped
              subst mapped
              intro c member
              rcases List.mem_cons.mp member with rfl | member
              · exact ⟨head, List.mem_cons_self, first⟩
              · obtain ⟨a, inside, mapsTo⟩ := exists_of_mapM_eq_some f rest bs others c member
                exact ⟨a, List.mem_cons_of_mem _ inside, mapsTo⟩

/-- An edit whose replacement holds only ids of the edited value or of `extra`, and whose
found value holds only ids of the edited value. -/
def EditBound (edit : Edit A) (extra : List LoanId) : Prop :=
  ∀ value replacement found, edit value = some (replacement, found) →
    ids replacement ⊆ ids value ++ extra ∧ ids found ⊆ ids value

/-- A rewrite under a bounded edit adds only `extra`, and its found values hold only ids of
the input. -/
theorem rewrite_ids {enter : Bool} {edit : Edit A} {extra : List LoanId}
    (bound : EditBound edit extra) :
    ∀ (fuel : Nat) (value : Value A) (result : Value A × List (Value A)),
      rewrite enter edit fuel value = some result →
        ids result.1 ⊆ ids value ++ extra ∧ idsList result.2 ⊆ ids value
  | 0, _, _, rewritten => by simp [rewrite] at rewritten
  | fuel + 1, value, result, rewritten => by
      cases edited : edit value with
      | some pair =>
          obtain ⟨replacement, found⟩ := pair
          simp only [rewrite, edited, Option.some.injEq] at rewritten
          subst rewritten
          obtain ⟨first, second⟩ := bound value replacement found edited
          refine ⟨first, ?_⟩
          simpa [idsList] using second
      | none =>
          cases value with
          | record declaration fields =>
              simp only [rewrite, edited, Option.bind_eq_bind, Option.pure_def] at rewritten
              cases mapped : fields.mapM (rewrite enter edit fuel) with
              | none => simp [mapped] at rewritten
              | some changed =>
                  simp only [mapped, Option.bind_some, Option.some.injEq] at rewritten
                  subst rewritten
                  have source := exists_of_mapM_eq_some _ fields changed mapped
                  constructor
                  · intro x member
                    simp only [ids, mem_idsList, List.mem_map] at member
                    obtain ⟨_, ⟨pair, inside, rfl⟩, here⟩ := member
                    obtain ⟨field, field_in, rewrote⟩ := source pair inside
                    rcases List.mem_append.mp ((rewrite_ids bound fuel field pair rewrote).1 here)
                      with old | new
                    · exact List.mem_append_left _ (mem_idsList.mpr ⟨field, field_in, old⟩)
                    · exact List.mem_append_right _ new
                  · intro x member
                    simp only [mem_idsList, List.mem_flatten, List.mem_map] at member
                    obtain ⟨found, ⟨_, ⟨pair, inside, rfl⟩, found_in⟩, here⟩ := member
                    obtain ⟨field, field_in, rewrote⟩ := source pair inside
                    have old := (rewrite_ids bound fuel field pair rewrote).2
                      (mem_idsList.mpr ⟨found, found_in, here⟩)
                    simp only [ids]
                    exact mem_idsList.mpr ⟨field, field_in, old⟩
          | mutable id child =>
              cases enter with
              | false =>
                  simp only [rewrite, edited, Bool.false_eq_true, ↓reduceIte, Option.pure_def,
                    Option.some.injEq] at rewritten
                  subst rewritten
                  exact ⟨List.subset_append_left _ _, by simp [idsList]⟩
              | true =>
                  simp only [rewrite, edited, ↓reduceIte, Option.bind_eq_bind,
                    Option.pure_def] at rewritten
                  cases inner : rewrite true edit fuel child with
                  | none => simp [inner] at rewritten
                  | some pair =>
                      simp only [inner, Option.bind_some, Option.some.injEq] at rewritten
                      subst rewritten
                      obtain ⟨first, second⟩ := rewrite_ids bound fuel child pair inner
                      constructor
                      · intro x member
                        simp only [ids, List.mem_cons] at member ⊢
                        rcases member with rfl | member
                        · simp
                        · rcases List.mem_append.mp (first member) with old | new
                          · simp [old]
                          · simp [new]
                      · intro x member
                        simp only [ids, List.mem_cons]
                        exact Or.inr (second member)
          | bottom | atom _ | reserved _ | loan _ | shared _ _ =>
              simp only [rewrite, edited, Option.pure_def, Option.some.injEq] at rewritten
              subst rewritten
              exact ⟨List.subset_append_left _ _, by simp [idsList]⟩

/-- The same bound for a rewrite of one frame of locals. -/
theorem rewriteLocals_ids {enter : Bool} {edit : Edit A} {extra : List LoanId}
    (bound : EditBound edit extra) (locals changed : Locals A) (found : List (Value A))
    (rewritten : rewriteLocals enter edit locals = some (changed, found)) :
    idsList (changed.map Prod.snd) ⊆ idsList (locals.map Prod.snd) ++ extra ∧
      idsList found ⊆ idsList (locals.map Prod.snd) := by
  unfold rewriteLocals at rewritten
  simp only [Option.bind_eq_bind, Option.pure_def] at rewritten
  cases mapped : locals.mapM (fun (entry : Nat × Value A) =>
      (rewrite enter edit 64 entry.2).bind fun pair => some ((entry.1, pair.1), pair.2)) with
  | none => simp [mapped] at rewritten
  | some results =>
      simp only [mapped, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at rewritten
      obtain ⟨rfl, rfl⟩ := rewritten
      have source := exists_of_mapM_eq_some _ locals results mapped
      have step : ∀ result ∈ results, ∃ entry ∈ locals,
          rewrite enter edit 64 entry.2 = some (result.1.2, result.2) := by
        intro result inside
        obtain ⟨entry, entry_in, mapsTo⟩ := source result inside
        cases inner : rewrite enter edit 64 entry.2 with
        | none => simp [inner] at mapsTo
        | some pair =>
            simp only [inner, Option.bind_some, Option.some.injEq] at mapsTo
            subst mapsTo
            exact ⟨entry, entry_in, inner⟩
      constructor
      · intro x member
        simp only [mem_idsList, List.mem_map] at member
        obtain ⟨_, ⟨_, ⟨result, inside, rfl⟩, rfl⟩, here⟩ := member
        obtain ⟨entry, entry_in, rewrote⟩ := step result inside
        rcases List.mem_append.mp ((rewrite_ids bound 64 entry.2 _ rewrote).1 here) with old | new
        · exact List.mem_append_left _
            (mem_idsList.mpr ⟨entry.2, List.mem_map.mpr ⟨entry, entry_in, rfl⟩, old⟩)
        · exact List.mem_append_right _ new
      · intro x member
        simp only [mem_idsList, List.mem_flatten, List.mem_map] at member
        obtain ⟨value, ⟨_, ⟨result, inside, rfl⟩, value_in⟩, here⟩ := member
        obtain ⟨entry, entry_in, rewrote⟩ := step result inside
        have old := (rewrite_ids bound 64 entry.2 _ rewrote).2
          (mem_idsList.mpr ⟨value, value_in, here⟩)
        exact mem_idsList.mpr ⟨entry.2, List.mem_map.mpr ⟨entry, entry_in, rfl⟩, old⟩

/-- `idsList` distributes over append. -/
theorem idsList_append : ∀ first second : List (Value A),
    idsList (first ++ second) = idsList first ++ idsList second
  | [], _ => rfl
  | value :: rest, second => by
      simp only [List.cons_append, idsList, idsList_append rest second, List.append_assoc]

/-- The ids of a context, by part. -/
theorem contextIds_eq (context : Context A) :
    contextIds context = idsList (context.locals.map Prod.snd) ++
      idsList (context.callers.flatten.map Prod.snd) ++ idsList context.dummies ++
        idsList context.roots := by
  simp only [contextIds, values, idsList_append]

/-- Four parts that each add only `extra` add only `extra` together. -/
theorem subset_four {a b c d a' b' c' d' extra : List LoanId} (first : a' ⊆ a ++ extra)
    (second : b' ⊆ b ++ extra) (third : c' ⊆ c ++ extra) (fourth : d' ⊆ d ++ extra) :
    a' ++ b' ++ c' ++ d' ⊆ a ++ b ++ c ++ d ++ extra := by
  intro x member
  simp only [List.mem_append] at member ⊢
  rcases member with ((here | here) | here) | here
  · rcases List.mem_append.mp (first here) with h | h <;> simp [h]
  · rcases List.mem_append.mp (second here) with h | h <;> simp [h]
  · rcases List.mem_append.mp (third here) with h | h <;> simp [h]
  · rcases List.mem_append.mp (fourth here) with h | h <;> simp [h]

/-- The rewrite bound for a list of values. -/
theorem mapM_rewrite_ids {enter : Bool} {edit : Edit A} {extra : List LoanId}
    (bound : EditBound edit extra) (values : List (Value A))
    (results : List (Value A × List (Value A)))
    (mapped : values.mapM (rewrite enter edit 64) = some results) :
    idsList (results.map Prod.fst) ⊆ idsList values ++ extra ∧
      idsList (results.map Prod.snd).flatten ⊆ idsList values := by
  have source := exists_of_mapM_eq_some _ values results mapped
  constructor
  · intro x member
    obtain ⟨_, inside, here⟩ := mem_idsList.mp member
    obtain ⟨result, result_in, rfl⟩ := List.mem_map.mp inside
    obtain ⟨value, value_in, rewrote⟩ := source result result_in
    rcases List.mem_append.mp ((rewrite_ids bound 64 value result rewrote).1 here) with old | new
    · exact List.mem_append_left _ (mem_idsList.mpr ⟨value, value_in, old⟩)
    · exact List.mem_append_right _ new
  · intro x member
    obtain ⟨found, inside, here⟩ := mem_idsList.mp member
    obtain ⟨list, list_in, found_in⟩ := List.mem_flatten.mp inside
    obtain ⟨result, result_in, rfl⟩ := List.mem_map.mp list_in
    obtain ⟨value, value_in, rewrote⟩ := source result result_in
    exact mem_idsList.mpr ⟨value, value_in,
      (rewrite_ids bound 64 value result rewrote).2 (mem_idsList.mpr ⟨found, found_in, here⟩)⟩

/-- The rewrite bound for a list of frames. -/
theorem mapM_rewriteLocals_ids {enter : Bool} {edit : Edit A} {extra : List LoanId}
    (bound : EditBound edit extra) (frames : List (Locals A))
    (results : List (Locals A × List (Value A)))
    (mapped : frames.mapM (rewriteLocals enter edit) = some results) :
    idsList ((results.map Prod.fst).flatten.map Prod.snd) ⊆
        idsList (frames.flatten.map Prod.snd) ++ extra ∧
      idsList (results.map Prod.snd).flatten ⊆ idsList (frames.flatten.map Prod.snd) := by
  have source := exists_of_mapM_eq_some _ frames results mapped
  have lift : ∀ frame ∈ frames, idsList (frame.map Prod.snd) ⊆
      idsList (frames.flatten.map Prod.snd) := by
    intro frame frame_in x member
    obtain ⟨value, inside, here⟩ := mem_idsList.mp member
    obtain ⟨entry, entry_in, rfl⟩ := List.mem_map.mp inside
    exact mem_idsList.mpr ⟨entry.2, List.mem_map.mpr
      ⟨entry, List.mem_flatten.mpr ⟨frame, frame_in, entry_in⟩, rfl⟩, here⟩
  constructor
  · intro x member
    obtain ⟨_, inside, here⟩ := mem_idsList.mp member
    obtain ⟨entry, entry_in, rfl⟩ := List.mem_map.mp inside
    obtain ⟨list, list_in, entry_in⟩ := List.mem_flatten.mp entry_in
    obtain ⟨result, result_in, rfl⟩ := List.mem_map.mp list_in
    obtain ⟨frame, frame_in, rewrote⟩ := source result result_in
    have inFrame : x ∈ idsList (result.1.map Prod.snd) :=
      mem_idsList.mpr ⟨entry.2, List.mem_map.mpr ⟨entry, entry_in, rfl⟩, here⟩
    rcases List.mem_append.mp
        ((rewriteLocals_ids bound frame result.1 result.2 rewrote).1 inFrame) with old | new
    · exact List.mem_append_left _ (lift frame frame_in old)
    · exact List.mem_append_right _ new
  · intro x member
    obtain ⟨found, inside, here⟩ := mem_idsList.mp member
    obtain ⟨list, list_in, found_in⟩ := List.mem_flatten.mp inside
    obtain ⟨result, result_in, rfl⟩ := List.mem_map.mp list_in
    obtain ⟨frame, frame_in, rewrote⟩ := source result result_in
    exact lift frame frame_in ((rewriteLocals_ids bound frame result.1 result.2 rewrote).2
      (mem_idsList.mpr ⟨found, found_in, here⟩))

/-- A unique rewrite returns one found value with ids of the context, adds only `extra`, and
keeps `next`. -/
theorem rewriteUnique_ids {enter : Bool} {edit : Edit A} {extra : List LoanId}
    (bound : EditBound edit extra) (context next : Context A) (value : Value A)
    (rewritten : rewriteUnique enter edit context = some (value, next)) :
    ids value ⊆ contextIds context ∧ contextIds next ⊆ contextIds context ++ extra ∧
      next.next = context.next := by
  unfold rewriteUnique at rewritten
  simp only [Option.bind_eq_bind, Option.pure_def] at rewritten
  cases localsResult : rewriteLocals enter edit context.locals with
  | none => simp [localsResult] at rewritten
  | some localsPair =>
  cases callersResult : context.callers.mapM (rewriteLocals enter edit) with
  | none => simp [localsResult, callersResult] at rewritten
  | some callers =>
  cases dummiesResult : context.dummies.mapM (rewrite enter edit 64) with
  | none => simp [localsResult, callersResult, dummiesResult] at rewritten
  | some dummies =>
  cases rootsResult : context.roots.mapM (rewrite enter edit 64) with
  | none => simp [localsResult, callersResult, dummiesResult, rootsResult] at rewritten
  | some roots =>
  simp only [localsResult, callersResult, dummiesResult, rootsResult, Option.bind_some]
    at rewritten
  obtain ⟨localsFirst, localsSecond⟩ :=
    rewriteLocals_ids bound context.locals localsPair.1 localsPair.2 localsResult
  obtain ⟨callersFirst, callersSecond⟩ :=
    mapM_rewriteLocals_ids bound context.callers callers callersResult
  obtain ⟨dummiesFirst, dummiesSecond⟩ :=
    mapM_rewrite_ids bound context.dummies dummies dummiesResult
  obtain ⟨rootsFirst, rootsSecond⟩ := mapM_rewrite_ids bound context.roots roots rootsResult
  split at rewritten
  · rename_i found' found single
    simp only [Option.some.injEq, Prod.mk.injEq] at rewritten
    obtain ⟨rfl, rfl⟩ := rewritten
    refine ⟨?_, ?_, rfl⟩
    · have inFound : idsList [found] ⊆ contextIds context := by
        rw [← single, idsList_append, idsList_append, idsList_append, contextIds_eq]
        intro x member
        simp only [List.mem_append] at member ⊢
        rcases member with ((here | here) | here) | here
        · exact Or.inl (Or.inl (Or.inl (localsSecond here)))
        · exact Or.inl (Or.inl (Or.inr (callersSecond here)))
        · exact Or.inl (Or.inr (dummiesSecond here))
        · exact Or.inr (rootsSecond here)
      intro x member
      exact inFound (by simp [idsList, member])
    · rw [contextIds_eq, contextIds_eq]
      exact subset_four localsFirst callersFirst dummiesFirst rootsFirst
  · simp at rewritten

/-- Activation moves ids inside the context and keeps `next`. -/
theorem activate_ids (id : LoanId) (context next : Context A)
    (activated : activate id context = some next) :
    contextIds next ⊆ contextIds context ∧ next.next = context.next := by
  unfold activate at activated
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at activated
  obtain ⟨⟨payload, middle⟩, first, rest⟩ := activated
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨⟨_, last⟩, second, rfl⟩ := rest
  obtain ⟨payloadIds, middleIds, middleNext⟩ := rewriteUnique_ids (extra := [])
    (by
      intro value replacement found edited
      cases value <;> simp only [reduceCtorEq] at edited
      split at edited
      · simp only [Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        rename_i same
        subst same
        constructor
        · intro x member
          simp only [ids, List.mem_cons, List.not_mem_nil, or_false] at member
          subst member
          simp [ids]
        · intro x member
          simp [ids, member]
      · simp at edited)
    context middle payload first
  obtain ⟨-, lastIds, lastNext⟩ := rewriteUnique_ids (extra := ids payload)
    (by
      intro value replacement found edited
      cases value <;> simp only [reduceCtorEq] at edited
      split at edited
      · simp only [Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        rename_i same
        subst same
        constructor
        · intro x member
          simp only [ids, List.mem_cons] at member
          simp only [ids, List.mem_append, List.mem_cons]
          rcases member with rfl | member
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr member
        · exact List.Subset.refl _
      · simp at edited)
    middle last _ second
  refine ⟨?_, lastNext.trans middleNext⟩
  intro x member
  rcases List.mem_append.mp (lastIds member) with old | new
  · simpa using middleIds old
  · exact payloadIds new

/-- Setting one field adds only the ids of the new field. -/
theorem mem_ids_set (fields : List (Value A)) (index : Nat) (new : Value A) :
    idsList (fields.set index new) ⊆ idsList fields ++ ids new := by
  intro x member
  obtain ⟨value, inside, here⟩ := mem_idsList.mp member
  rcases List.mem_or_eq_of_mem_set inside with old | rfl
  · exact List.mem_append_left _ (mem_idsList.mpr ⟨value, old, here⟩)
  · exact List.mem_append_right _ here

/-- A focused child holds ids of the value, and a rebuild adds only the ids of the new
child. -/
theorem focus_ids : ∀ (steps : List Step) (value child : Value A) (back : Value A → Value A),
    focus steps value = some (.ready child back) →
      ids child ⊆ ids value ∧ ∀ new, ids (back new) ⊆ ids value ++ ids new
  | [], value, child, back, focused => by
      simp only [focus, Option.some.injEq, Focus.ready.injEq] at focused
      obtain ⟨rfl, rfl⟩ := focused
      exact ⟨List.Subset.refl _, fun _ => List.subset_append_right _ _⟩
  | .deref :: rest, value, child, back, focused => by
      cases value <;> simp only [focus, reduceCtorEq, Option.some.injEq] at focused
      rename_i owner inner
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at focused
      obtain ⟨result, found, rebuilt⟩ := focused
      cases result with
      | activate _ => simp at rebuilt
      | ready child' back' =>
          simp only [Option.pure_def, Option.some.injEq, Focus.ready.injEq] at rebuilt
          obtain ⟨rfl, rfl⟩ := rebuilt
          obtain ⟨childIds, backIds⟩ := focus_ids rest inner child' back' found
          refine ⟨fun x member => by simp [ids, childIds member], fun new x member => ?_⟩
          simp only [ids, List.mem_cons] at member
          rcases member with rfl | member
          · simp [ids]
          · rcases List.mem_append.mp (backIds new member) with old | added
            · simp [ids, old]
            · simp [added]
  | .field declaration index :: rest, value, child, back, focused => by
      cases value <;> simp only [focus, reduceCtorEq] at focused
      rename_i actual fields
      simp only [Option.bind_eq_bind, Option.pure_def] at focused
      split at focused
      · simp at focused
      simp only [Option.bind_eq_some_iff] at focused
      obtain ⟨field, field_at, result, found, rebuilt⟩ := focused
      cases result with
      | activate _ => simp at rebuilt
      | ready child' back' =>
          simp only [Option.some.injEq, Focus.ready.injEq] at rebuilt
          obtain ⟨rfl, rfl⟩ := rebuilt
          have field_in : field ∈ fields := List.mem_of_getElem? field_at
          obtain ⟨childIds, backIds⟩ := focus_ids rest field child' back' found
          have fieldIds : ids field ⊆ ids (.record actual fields) := fun x member => by
            simp only [ids]
            exact mem_idsList.mpr ⟨field, field_in, member⟩
          refine ⟨fun x member => fieldIds (childIds member), fun new x member => ?_⟩
          simp only [ids] at member
          rcases List.mem_append.mp (mem_ids_set fields index (back' new) member) with old | built
          · exact List.mem_append_left _ (by simpa [ids] using old)
          · rcases List.mem_append.mp (backIds new built) with old | added
            · exact List.mem_append_left _ (fieldIds old)
            · exact List.mem_append_right _ added

/-- When every value after is a value before or one of `extra`, every id after is an id before
or an id of `extra`. -/
theorem contextIds_of_values {context next : Context A} {extra : List (Value A)}
    (moved : ∀ value ∈ values next, value ∈ values context ∨ value ∈ extra) :
    contextIds next ⊆ contextIds context ++ idsList extra := by
  intro x member
  obtain ⟨value, inside, here⟩ := mem_contextIds.mp member
  rcases moved value inside with old | new
  · exact List.mem_append_left _ (mem_contextIds.mpr ⟨value, old, here⟩)
  · exact List.mem_append_right _ (mem_idsList.mpr ⟨value, new, here⟩)

/-- A read local is a value of the frame. -/
theorem getLocal_mem (index : Nat) : ∀ (locals : Locals A) (value : Value A),
    getLocal index locals = some value → value ∈ locals.map Prod.snd
  | [], _, found => by simp [getLocal] at found
  | (key, old) :: rest, value, found => by
      unfold getLocal at found
      split at found
      · simp only [Option.some.injEq] at found
        subst found
        simp
      · exact List.mem_cons_of_mem _ (getLocal_mem index rest value found)

/-- After a write, every local is an old local or the written value. -/
theorem putLocal_mem (index : Nat) (value : Value A) : ∀ (locals written : Locals A),
    putLocal index value locals = some written →
      ∀ other ∈ written.map Prod.snd, other ∈ locals.map Prod.snd ∨ other = value
  | [], _, put => by simp [putLocal] at put
  | (key, old) :: rest, written, put => by
      unfold putLocal at put
      split at put
      · simp only [Option.some.injEq] at put
        subst put
        intro other member
        simp only [List.map_cons, List.mem_cons] at member ⊢
        rcases member with rfl | member
        · exact Or.inr rfl
        · exact Or.inl (Or.inr member)
      · cases inner : putLocal index value rest with
        | none => simp [inner] at put
        | some tail =>
            simp only [inner, Option.map_some, Option.some.injEq, Functor.map] at put
            subst put
            intro other member
            simp only [List.map_cons, List.mem_cons] at member ⊢
            rcases member with rfl | member
            · exact Or.inl (Or.inl rfl)
            · rcases putLocal_mem index value rest tail inner other member with old | rfl
              · exact Or.inl (Or.inr old)
              · exact Or.inr rfl

/-- An assignment adds only the ids of the assigned value and keeps `next`. -/
theorem assign_ids (destination : Nat) (value : Value A) (context next : Context A)
    (assigned : assign destination value context = some next) :
    contextIds next ⊆ contextIds context ++ ids value ∧ next.next = context.next := by
  unfold assign at assigned
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at assigned
  obtain ⟨old, found, rest⟩ := assigned
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨written, put, rfl⟩ := rest
  refine ⟨List.Subset.trans (contextIds_of_values (context := context) (extra := [value]) ?_)
    (by simp [idsList]), rfl⟩
  · intro other member
    have split : other ∈ written.map Prod.snd ∨
        other ∈ context.callers.flatten.map Prod.snd ∨ other = old ∨
          other ∈ context.dummies ∨ other ∈ context.roots := by
      simpa [values, or_assoc] using member
    rcases split with here | here | rfl | here | here
    · rcases putLocal_mem destination value context.locals written put other here with old | rfl
      · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inl old)))
      · simp
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inr here)))
    · exact Or.inl (by
        simp only [values, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (getLocal_mem destination context.locals other found))))
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inr here))
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inr here)

/-- An access moves ids inside the context and keeps `next`. The accessed value and every
rebuild stay within the local that holds them. -/
theorem access_ids (place : BorrowOrigins.Place) : ∀ (fuel : Nat) (context : Context A)
    (value : Value A) (back : Value A → Value A) (index : Nat) (next : Context A),
    access place fuel context = some (value, back, index, next) →
      contextIds next ⊆ contextIds context ∧ next.next = context.next ∧
        ∃ old ∈ next.locals.map Prod.snd, ids value ⊆ ids old ∧
          ∀ new, ids (back new) ⊆ ids old ++ ids new
  | 0, _, _, _, _, _, accessed => by simp [access] at accessed
  | fuel + 1, context, value, back, index, next, accessed => by
      simp only [access, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff]
        at accessed
      obtain ⟨old, found, result, focused, rest⟩ := accessed
      cases result with
      | ready child rebuild =>
          simp only [Option.some.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          obtain ⟨childIds, backIds⟩ := focus_ids _ old child rebuild focused
          exact ⟨List.Subset.refl _, rfl, old, getLocal_mem _ _ old found, childIds, backIds⟩
      | activate id =>
          simp only [Option.bind_eq_some_iff] at rest
          obtain ⟨middle, activated, rest⟩ := rest
          obtain ⟨middleIds, middleNext⟩ := activate_ids id context middle activated
          obtain ⟨lastIds, lastNext, located⟩ :=
            access_ids place fuel middle value back index next rest
          exact ⟨fun x member => middleIds (lastIds member), lastNext.trans middleNext, located⟩

/-- A bounded search finds every id that the value holds: it answers `true` at fuel `0`, and it
inspects every node above that depth. -/
theorem contains_of_mem {x : LoanId} {test : Value A → Bool}
    (found : ∀ value, x ∈ ids value → x ∉ idsList (children value) → test value = true) :
    ∀ (fuel : Nat) (value : Value A), x ∈ ids value → contains test fuel value = true
  | 0, _, _ => rfl
  | fuel + 1, value, member => by
      unfold contains
      by_cases below : x ∈ idsList (children value)
      · obtain ⟨child, child_in, here⟩ := mem_idsList.mp below
        have deeper := contains_of_mem found fuel child here
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨child, child_in, deeper⟩
      · simp [found value member below]

/-- The derived equality test on loan ids is reflexive. -/
theorem loanId_beq_self (id : LoanId) : (id == id) = true := by
  cases id
  show instBEqLoanId.beq _ _ = true
  unfold instBEqLoanId.beq
  simp

/-- `hasId` finds every id that the value holds. -/
theorem hasId_of_mem {x : LoanId} {value : Value A} (member : x ∈ ids value) :
    hasId x value = true := by
  unfold hasId
  apply contains_of_mem _ 64 value member
  intro node inside below
  cases node <;> simp_all [ids, children, idsList, loanId_beq_self]

/-- `fresh` mints `⟨context.next⟩`, and only when no value of the context holds it. -/
theorem fresh_not_mem {context : Context A} {id : LoanId} (minted : fresh context = some id) :
    id = ⟨context.next⟩ ∧ id ∉ contextIds context := by
  unfold fresh at minted
  dsimp only at minted
  split at minted
  · simp at minted
  · rename_i absent
    simp only [Option.some.injEq] at minted
    subst minted
    refine ⟨rfl, fun member => absent ?_⟩
    obtain ⟨value, inside, here⟩ := mem_contextIds.mp member
    exact List.any_eq_true.mpr ⟨value, inside, hasId_of_mem here⟩

/-- The part of `borrow` after the access: write the replacement, then assign the
reference. -/
theorem borrow_tail {destination index : Nat} {middle next : Context A} {value old : Value A}
    {back : Value A → Value A} {id : LoanId} {replacement reference : Value A}
    {locals : Locals A} (old_in : old ∈ middle.locals.map Prod.snd)
    (valueIds : ids value ⊆ ids old) (backIds : ∀ new, ids (back new) ⊆ ids old ++ ids new)
    (replaced : ids replacement ⊆ id :: ids value) (referenced : ids reference ⊆ id :: ids value)
    (put : putLocal index (back replacement) middle.locals = some locals)
    (assigned : assign destination reference
      { middle with locals, next := middle.next + 1 } = some next) :
    contextIds next ⊆ contextIds middle ++ [id] ∧ next.next = middle.next + 1 := by
  obtain ⟨assignedIds, assignedNext⟩ := assign_ids destination reference _ next assigned
  refine ⟨?_, assignedNext⟩
  have oldIds : ids old ⊆ contextIds middle := fun x member =>
    mem_contextIds.mpr ⟨old, by simp only [values, List.mem_append]; exact Or.inl (Or.inl
      (Or.inl old_in)), member⟩
  have valueIn : ∀ x, x ∈ id :: ids value → x ∈ contextIds middle ++ [id] := by
    intro x member
    rcases List.mem_cons.mp member with rfl | member
    · simp
    · exact List.mem_append_left _ (oldIds (valueIds member))
  have written : contextIds { middle with locals, next := middle.next + 1 } ⊆
      contextIds middle ++ idsList [back replacement] := by
    apply contextIds_of_values
    intro other member
    have split : other ∈ locals.map Prod.snd ∨
        other ∈ middle.callers.flatten.map Prod.snd ∨ other ∈ middle.dummies ∨
          other ∈ middle.roots := by
      simpa [values, or_assoc] using member
    rcases split with here | here | here | here
    · rcases putLocal_mem index _ middle.locals locals put other here with old' | rfl
      · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inl old')))
      · simp
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inr here)))
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inr here))
    · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inr here)
  intro x member
  rcases List.mem_append.mp (assignedIds member) with before | new
  · rcases List.mem_append.mp (written before) with old' | built
    · exact List.mem_append_left _ old'
    · have built : x ∈ ids (back replacement) := by simpa [idsList] using built
      rcases List.mem_append.mp (backIds replacement built) with inOld | inReplacement
      · exact List.mem_append_left _ (oldIds inOld)
      · exact valueIn x (replaced inReplacement)
  · exact valueIn x (referenced new)

/-- A successful borrow advances `next` by one and adds no id except `⟨context.next⟩`. -/
theorem borrow_ids_next (destination : Nat) (kind : BorrowOrigins.BorrowKind)
    (place : BorrowOrigins.Place) (context next : Context A)
    (borrowed : borrow destination kind place context = some next) :
    contextIds next ⊆ contextIds context ++ [⟨context.next⟩] ∧ next.next = context.next + 1 := by
  unfold borrow at borrowed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at borrowed
  obtain ⟨⟨value, back, index, middle⟩, accessed, rest⟩ := borrowed
  obtain ⟨middleIds, middleNext, old, old_in, valueIds, backIds⟩ :=
    access_ids place 16 context value back index middle accessed
  split at rest
  · simp at rest
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨id, minted, locals, put, assigned⟩ := rest
  have idEq : id = ⟨context.next⟩ := by rw [(fresh_not_mem minted).1, middleNext]
  have finish : contextIds next ⊆ contextIds middle ++ [id] ∧ next.next = middle.next + 1 := by
    cases kind
    · exact borrow_tail old_in valueIds backIds (by simp [ids]) (List.Subset.refl _) put assigned
    · exact borrow_tail old_in valueIds backIds (List.Subset.refl _) (by simp [ids]) put assigned
  refine ⟨fun x member => ?_, by rw [finish.2, middleNext]⟩
  rcases List.mem_append.mp (finish.1 member) with old' | new
  · exact List.mem_append_left _ (middleIds old')
  · rw [← idEq]
    exact List.mem_append_right _ new

/-- After a successful borrow, `next` is one above its value before. -/
theorem borrow_next (destination : Nat) (kind : BorrowOrigins.BorrowKind)
    (place : BorrowOrigins.Place) (context next : Context A)
    (borrowed : borrow destination kind place context = some next) :
    next.next = context.next + 1 :=
  (borrow_ids_next destination kind place context next borrowed).2

/-- After a successful borrow, every id of the values is an id before or `⟨context.next⟩`. -/
theorem borrow_ids (destination : Nat) (kind : BorrowOrigins.BorrowKind)
    (place : BorrowOrigins.Place) (context next : Context A)
    (borrowed : borrow destination kind place context = some next) (x : LoanId)
    (member : x ∈ contextIds next) : x ∈ contextIds context ∨ x = ⟨context.next⟩ := by
  rcases List.mem_append.mp ((borrow_ids_next destination kind place context next borrowed).1
    member) with old | new
  · exact Or.inl old
  · exact Or.inr (List.mem_singleton.mp new)

/-- `StorageLive` adds a `bottom` local: no id is added and `next` is kept. -/
theorem live_ids (calls : Calls A) (statement index : Nat) (context next : Context A)
    (stepped : step calls (.live statement index) context = some next) :
    contextIds next ⊆ contextIds context ∧ next.next = context.next := by
  simp only [step] at stepped
  split at stepped
  · simp at stepped
  simp only [Option.some.injEq] at stepped
  subst stepped
  refine ⟨?_, rfl⟩
  intro x member
  rw [contextIds_eq] at member ⊢
  simpa [idsList, ids] using member

/-- `StorageDead` moves a value to the dummies: no id is added and `next` is kept. -/
theorem dead_ids (calls : Calls A) (statement index : Nat) (context next : Context A)
    (stepped : step calls (.dead statement index) context = some next) :
    contextIds next ⊆ contextIds context ∧ next.next = context.next := by
  simp only [step] at stepped
  have kept := storageDead_keeps_values index context next stepped
  refine ⟨fun x member => ?_, ?_⟩
  · obtain ⟨value, inside, here⟩ := mem_contextIds.mp member
    exact mem_contextIds.mpr ⟨value, kept.mem_iff.mp inside, here⟩
  · unfold storageDead at stepped
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
    obtain ⟨⟨value, locals⟩, -, rest⟩ := stepped
    split at rest
    · simp at rest
    · simp at rest
    · simp only [Option.pure_def, Option.some.injEq] at rest
      subst rest
      rfl

/-- The hypothesis on the call oracle: `next` does not decrease, and every id that a call
returns or leaves in its context is an id of its input or has an index in
`[input.next, output.next)`. The interpreter does not prove it; a caller states it. -/
def MintsAbove (calls : Calls A) : Prop :=
  ∀ callee input result output, calls callee input = some (result, output) →
    input.next ≤ output.next ∧ ∀ x ∈ ids result ++ contextIds output,
      x ∈ contextIds input ∨ (input.next ≤ x.index ∧ x.index < output.next)

/-- Under `MintsAbove`, a call adds only ids with an index in `[context.next, next.next)`. -/
theorem call_ids (calls : Calls A) (oracle : MintsAbove calls)
    (statement callee argument destination : Nat) (unwind : List BorrowOrigins.Instruction)
    (context next : Context A)
    (stepped : step calls (.call statement callee argument destination unwind) context =
      some next) :
    context.next ≤ next.next ∧ ∀ x ∈ contextIds next,
      x ∈ contextIds context ∨ (context.next ≤ x.index ∧ x.index < next.next) := by
  simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
  obtain ⟨value, found, rest⟩ := stepped
  simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at rest
  obtain ⟨-, locals, put, ⟨result, output⟩, called, assigned⟩ := rest
  obtain ⟨assignedIds, assignedNext⟩ := assign_ids destination result output next assigned
  obtain ⟨grows, minted⟩ := oracle callee _ result output called
  have inputIds : contextIds (Context.mk [(1, value)] (locals :: context.callers)
      context.dummies context.roots context.next) ⊆ contextIds context := by
    have moved := contextIds_of_values (context := context) (extra := [Value.bottom])
      (next := Context.mk [(1, value)] (locals :: context.callers) context.dummies context.roots
        context.next)
      (by
        intro other member
        have split : other = value ∨ other ∈ locals.map Prod.snd ∨
            other ∈ context.callers.flatten.map Prod.snd ∨ other ∈ context.dummies ∨
              other ∈ context.roots := by
          simpa [values, or_assoc] using member
        rcases split with rfl | here | here | here | here
        · exact Or.inl (by
            simp only [values, List.mem_append]
            exact Or.inl (Or.inl (Or.inl (getLocal_mem argument context.locals other found))))
        · rcases putLocal_mem argument _ context.locals locals put other here with old | rfl
          · exact Or.inl (by
              simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inl old)))
          · simp
        · exact Or.inl (by
            simp only [values, List.mem_append]; exact Or.inl (Or.inl (Or.inr here)))
        · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inl (Or.inr here))
        · exact Or.inl (by simp only [values, List.mem_append]; exact Or.inr here))
    simpa [idsList, ids] using moved
  refine ⟨assignedNext ▸ grows, fun x member => ?_⟩
  rw [assignedNext]
  have inResult : x ∈ ids result ++ contextIds output := by
    rcases List.mem_append.mp (assignedIds member) with old | new
    · exact List.mem_append_right _ old
    · exact List.mem_append_left _ new
  rcases minted x inResult with old | range
  · exact Or.inl (inputIds old)
  · exact Or.inr range

/-- Under `MintsAbove`, one successful step adds only ids with an index in
`[context.next, next.next)`, and `next` does not decrease. -/
theorem step_ids (calls : Calls A) (oracle : MintsAbove calls)
    (instruction : BorrowOrigins.Instruction) (context next : Context A)
    (stepped : step calls instruction context = some next) :
    context.next ≤ next.next ∧ ∀ x ∈ contextIds next,
      x ∈ contextIds context ∨ (context.next ≤ x.index ∧ x.index < next.next) := by
  cases instruction with
  | live statement index =>
      obtain ⟨kept, same⟩ := live_ids calls statement index context next stepped
      exact ⟨Nat.le_of_eq same.symm, fun x member => Or.inl (kept member)⟩
  | dead statement index =>
      obtain ⟨kept, same⟩ := dead_ids calls statement index context next stepped
      exact ⟨Nat.le_of_eq same.symm, fun x member => Or.inl (kept member)⟩
  | borrow statement destination kind place =>
      obtain ⟨added, advanced⟩ := borrow_ids_next destination kind place context next stepped
      refine ⟨by omega, fun x member => ?_⟩
      rcases List.mem_append.mp (added member) with old | new
      · exact Or.inl old
      · rw [List.mem_singleton.mp new, advanced]
        exact Or.inr ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | call statement callee argument destination unwind =>
      exact call_ids calls oracle statement callee argument destination unwind context next
        stepped
  | ret _ => simp [step] at stepped
  | unwind _ => simp [step] at stepped

/-- Under `MintsAbove`, a successful run adds only ids with an index in
`[context.next, next.next)`. It does not state that ids are distinct along the run. -/
theorem run_ids (calls : Calls A) (oracle : MintsAbove calls) :
    ∀ (body : BorrowOrigins.Body) (context next : Context A),
      run calls body context = some next →
        context.next ≤ next.next ∧ ∀ x ∈ contextIds next,
          x ∈ contextIds context ∨ (context.next ≤ x.index ∧ x.index < next.next)
  | [], context, next, ran => by
      simp only [run, Option.some.injEq] at ran
      subst ran
      exact ⟨Nat.le_refl _, fun x member => Or.inl member⟩
  | instruction :: rest, context, next, ran => by
      simp only [run, Option.bind_eq_some_iff] at ran
      obtain ⟨middle, stepped, ran⟩ := ran
      obtain ⟨first, firstIds⟩ := step_ids calls oracle instruction context middle stepped
      obtain ⟨second, secondIds⟩ := run_ids calls oracle rest middle next ran
      refine ⟨Nat.le_trans first second, fun x member => ?_⟩
      rcases secondIds x member with old | ⟨low, high⟩
      · rcases firstIds x old with older | ⟨low', high'⟩
        · exact Or.inl older
        · exact Or.inr ⟨low', Nat.lt_of_lt_of_le high' second⟩
      · exact Or.inr ⟨Nat.le_trans first low, high⟩

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ids' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.idsList' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.idsList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_idsList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_idsList

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contextIds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contextIds

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_contextIds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_contextIds

/-- info: 'Minerva.Verification.Issy.BorrowLoans.exists_of_mapM_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.exists_of_mapM_eq_some

/-- info: 'Minerva.Verification.Issy.BorrowLoans.EditBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.EditBound

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewrite_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewrite_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteLocals_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteLocals_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.idsList_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.idsList_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contextIds_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contextIds_eq

/-- info: 'Minerva.Verification.Issy.BorrowLoans.subset_four' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.subset_four

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mapM_rewrite_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mapM_rewrite_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mapM_rewriteLocals_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mapM_rewriteLocals_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.rewriteUnique_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.rewriteUnique_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.activate_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.activate_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_ids_set' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_ids_set

/-- info: 'Minerva.Verification.Issy.BorrowLoans.focus_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.focus_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contextIds_of_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contextIds_of_values

/-- info: 'Minerva.Verification.Issy.BorrowLoans.getLocal_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.getLocal_mem

/-- info: 'Minerva.Verification.Issy.BorrowLoans.putLocal_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.putLocal_mem

/-- info: 'Minerva.Verification.Issy.BorrowLoans.assign_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.assign_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.access_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.access_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contains_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contains_of_mem

/-- info: 'Minerva.Verification.Issy.BorrowLoans.loanId_beq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.loanId_beq_self

/-- info: 'Minerva.Verification.Issy.BorrowLoans.hasId_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.hasId_of_mem

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fresh_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fresh_not_mem

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_tail

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_ids_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_ids_next

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_next

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.live_ids' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.live_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.dead_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.dead_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.MintsAbove' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.MintsAbove

/-- info: 'Minerva.Verification.Issy.BorrowLoans.call_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.call_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.step_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.step_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.run_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.run_ids
