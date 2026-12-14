import Minerva.Verification.Issy.BorrowLoanLedger

/-! Closure of the loan call contract.

`BorrowLoans` takes calls as an oracle `calls : Calls A`. The ledger modules use four call laws:
`MintsAbove`, `RestoresNone` (through `DummiesGrow`), `NoCopy` and `KeepsIds`. `Contract`
bundles `MintsAbove`, `NoCopy`, `KeepsIds` and `DummiesGrow`; `Contract.silent` gives
`RestoresNone`. The empty oracle satisfies it (`contract_empty`).

The mirror has no constructor from bodies to `Calls`. `callOf table calls` is the smallest one
that matches the call instruction: the step gives the callee the whole caller context with a
pushed frame `[(1, argument)]`, and `callOf` runs the table body on it with `execute` under
`calls`. `tableCalls table depth` iterates `callOf` from the empty oracle, so a call nested
deeper than `depth` refuses.

Frame discipline. The callee sees every value of the caller context: caller frames, dummies and
roots. It reaches them only through `activate` (a deref of a reserved argument) and `fresh`.
`execute` ends with `leave`, which returns local `0`, moves every other callee local to the
dummies and pops the frame, so `result :: values output` is a permutation of the values before
`leave` (`leave_tally`).

Closure. `Contract calls → Contract (callOf table calls)` holds for every table
(`contract_callOf`), with no premise on the bodies. A `Body` has no instruction that ends a
borrow: an end is an `Edge.finish` of a history, never an instruction. So no callee restores,
no callee drops an id, and every non-call step keeps every holder (`step_keeps`). By induction
on the depth every `tableCalls table depth` satisfies the contract (`contract_tableCalls`). The
ledger theorems then hold for programs with calls from a body table, with premises on the start
context only (`table_available_iff`, `table_restored_once`, `table_ledger_partition`,
`table_occurrence_exact`). The history is flat: interpreter edges of the top frame, with each
call one atomic edge. Exactness holds there because no callee restores.

Nested histories. `nestedCall callee calls` runs a history with end edges inside the callee.
It keeps `NoCopy` and `DummiesGrow`, so `RestoresNone` holds, but it fails `KeepsIds` when the
callee ends a caller borrow (`ending_call_breaks_keeps`): the restoration is invisible to the
observer and the partition loses the origin. `RestoresNone` and `KeepsIds` do not fail
together.

Trusted: the mirror `BorrowLoans`, and `PairUnique` and `NextAbove` of the start context.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

open BorrowOrigins (Instruction BorrowKind Place Body)

/-! ## The contract -/

/-- The four call laws of the ledger. `DummiesGrow` gives `RestoresNone`. -/
structure Contract (calls : Calls A) : Prop where
  mints : MintsAbove calls
  copy : NoCopy calls
  keeps : KeepsIds calls
  grow : DummiesGrow calls

/-- Under the contract, no call step is a restoration. -/
theorem Contract.silent {calls : Calls A} (contract : Contract calls) : RestoresNone calls :=
  restoresNone_of_dummiesGrow contract.grow

/-- The oracle in which every call refuses. -/
def emptyCalls : Calls A := fun _ _ => none

/-- The empty oracle satisfies the contract. -/
theorem contract_empty : Contract (emptyCalls : Calls A) where
  mints := fun _ _ _ _ called => by simp [emptyCalls] at called
  copy := fun _ _ _ _ called => by simp [emptyCalls] at called
  keeps := fun _ _ _ _ called => by simp [emptyCalls] at called
  grow := fun _ _ _ _ called => by simp [emptyCalls] at called

/-! ## Return -/

private theorem removeLocal_values (index : Nat) :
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
            exact ((removeLocal_values index tail remaining moved inner).cons found).trans
              (List.Perm.swap _ _ _)

/-- `leave` as its parts: the return slot, the other locals to the dummies, the frame popped. -/
theorem leave_eq {context output : Context A} {result : Value A}
    (left : leave context = some (result, output)) :
    ∃ locals, removeLocal 0 context.locals = some (result, locals) ∧
      output = { context with
        locals := context.callers.headD []
        callers := context.callers.drop 1
        dummies := locals.map Prod.snd ++ context.dummies } := by
  unfold leave at left
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at left
  obtain ⟨⟨returned, locals⟩, removed, rest⟩ := left
  dsimp only at rest
  split at rest
  · simp at rest
  split at rest
  · simp at rest
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at rest
  obtain ⟨rfl, rfl⟩ := rest
  exact ⟨locals, removed, rfl⟩

/-- `leave` keeps every holder: the result and the output hold what the frame held. -/
theorem leave_tally {context output : Context A} {result : Value A}
    (left : leave context = some (result, output)) (entry : Holder × LoanId) :
    tally entry (result :: values output) = tally entry (values context) := by
  obtain ⟨locals, removed, rfl⟩ := leave_eq left
  have moved := tally_perm entry (removeLocal_values 0 context.locals locals result removed)
  have frames : (context.callers.headD []).map Prod.snd ++
      (context.callers.drop 1).flatten.map Prod.snd = context.callers.flatten.map Prod.snd := by
    cases context.callers <;> simp
  have split := congrArg (tally entry) frames
  rw [tally_append] at split
  rw [tally_cons] at moved
  simp only [values, tally_cons, tally_append] at moved ⊢
  omega

/-- `leave` keeps `next`. -/
theorem leave_next {context output : Context A} {result : Value A}
    (left : leave context = some (result, output)) : output.next = context.next := by
  obtain ⟨_, _, rfl⟩ := leave_eq left
  rfl

/-- `leave` never shrinks the dummies. -/
theorem leave_dummies {context output : Context A} {result : Value A}
    (left : leave context = some (result, output)) :
    context.dummies.length ≤ output.dummies.length := by
  obtain ⟨_, _, rfl⟩ := leave_eq left
  simp

/-! ## Bodies as call oracles -/

private theorem execute_cons (calls : Calls A) (instruction : Instruction) (rest : Body)
    (context : Context A) (final : ∀ statement, instruction ≠ .ret statement)
    (unwind : ∀ statement, instruction ≠ .unwind statement) :
    execute calls (instruction :: rest) context =
      (step calls instruction context).bind (execute calls rest) := by
  cases instruction with
  | ret statement => exact absurd rfl (final statement)
  | unwind statement => exact absurd rfl (unwind statement)
  | _ => rfl

/-- A successful `execute` is a run of the non-final instructions, then `leave`. -/
theorem execute_split (calls : Calls A) :
    ∀ (body : Body) {context output : Context A} {result : Value A},
      execute calls body context = some (result, output) →
        ∃ init last, run calls init context = some last ∧ leave last = some (result, output)
  | [], _, _, _, ran => by simp [execute] at ran
  | instruction :: rest, context, output, result, ran => by
      have general : (∀ statement, instruction ≠ .ret statement) →
          (∀ statement, instruction ≠ .unwind statement) →
          ∃ init last, run calls init context = some last ∧
            leave last = some (result, output) := by
        intro final unwind
        rw [execute_cons calls instruction rest context final unwind,
          Option.bind_eq_some_iff] at ran
        obtain ⟨middle, stepped, ran⟩ := ran
        obtain ⟨init, last, walked, left⟩ := execute_split calls rest ran
        exact ⟨instruction :: init, last, by simp [run, stepped, walked], left⟩
      cases instruction with
      | ret statement =>
          cases rest with
          | nil => exact ⟨[], context, rfl, ran⟩
          | cons _ _ => simp [execute] at ran
      | unwind statement => simp [execute] at ran
      | live _ _ => exact general (by simp) (by simp)
      | dead _ _ => exact general (by simp) (by simp)
      | borrow _ _ _ _ => exact general (by simp) (by simp)
      | call _ _ _ _ _ => exact general (by simp) (by simp)

/-- A table of callee bodies. -/
abbrev Table := Nat → Option Body

/-- The oracle of a body table: run the callee body with `execute` under `calls`. -/
def callOf (table : Table) (calls : Calls A) : Calls A := fun callee input =>
  (table callee).bind fun body => execute calls body input

/-- Calls from a body table, nested at most `depth` deep. -/
def tableCalls (table : Table) : Nat → Calls A
  | 0 => emptyCalls
  | depth + 1 => callOf table (tableCalls table depth)

/-- A call of `callOf` is a run of a table body, then `leave`. -/
theorem callOf_split {table : Table} {calls : Calls A} {callee : Nat}
    {input output : Context A} {result : Value A}
    (called : callOf table calls callee input = some (result, output)) :
    ∃ init last, run calls init input = some last ∧ leave last = some (result, output) := by
  simp only [callOf, Option.bind_eq_some_iff] at called
  obtain ⟨body, -, ran⟩ := called
  exact execute_split calls body ran

/-! ## Holders along steps, without the invariant -/

/-- Equal holder counts give equal ids. -/
theorem mem_of_tally {first second : List (Value A)}
    (same : ∀ entry, tally entry second = tally entry first) {z : LoanId}
    (member : z ∈ idsList first) : z ∈ idsList second := by
  have positive := mem_idsList_iff_held.mp member
  apply mem_idsList_iff_held.mpr
  unfold held at positive ⊢
  simp only [same]
  exact positive

/-- More holders keep the ids. -/
theorem mem_of_held {first second : List (Value A)}
    (more : ∀ z, held z first ≤ held z second) {z : LoanId}
    (member : z ∈ idsList first) : z ∈ idsList second :=
  mem_idsList_iff_held.mpr (Nat.lt_of_lt_of_le (mem_idsList_iff_held.mp member) (more z))

/-- `activate` keeps the holders of every id. -/
theorem activate_held {x : LoanId} {context next : Context A}
    (activated : activate x context = some next) (z : LoanId) :
    held z (values next) = held z (values context) := by
  have counts := activate_tally activated
  have l := counts (.loan, z); have m := counts (.mutable, z)
  have s := counts (.shared, z); have r := counts (.reserved, z)
  unfold held
  by_cases same : z = x
  · subst same
    simp only [mark, ↓reduceIte, reduceCtorEq, Prod.mk.injEq, and_true] at l m s r
    omega
  · simp only [mark, Prod.mk.injEq, Ne.symm same, and_false, ↓reduceIte] at l m s r
    omega

/-- An access keeps the holders of every id. -/
theorem access_held {place : Place} :
    ∀ (fuel : Nat) {context accessed : Context A} {value : Value A}
      {back : Value A → Value A} {index : Nat},
      access place fuel context = some (value, back, index, accessed) →
        ∀ z, held z (values accessed) = held z (values context)
  | 0, _, _, _, _, _, found => by simp [access] at found
  | fuel + 1, context, accessed, value, back, index, found => by
      simp only [access, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found
      obtain ⟨old, -, result, -, rest⟩ := found
      cases result with
      | ready child rebuild =>
          simp only [Option.some.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          exact fun _ => rfl
      | activate id =>
          simp only [Option.bind_eq_some_iff] at rest
          obtain ⟨middle, activated, rest⟩ := rest
          exact fun z => (access_held fuel rest z).trans (activate_held activated z)

/-- A borrow loses no holder. -/
theorem borrow_held {destination : Nat} {kind : BorrowKind} {place : Place}
    {context next : Context A} (borrowed : borrow destination kind place context = some next)
    (z : LoanId) : held z (values context) ≤ held z (values next) := by
  unfold borrow at borrowed
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at borrowed
  obtain ⟨⟨value, back, index, middle⟩, accessed, rest⟩ := borrowed
  have middleHeld := access_held 16 accessed z
  obtain ⟨source, found, focused⟩ := access_ready accessed
  obtain ⟨hole, plugged, backs⟩ := focus_hole focused
  split at rest
  · simp at rest
  split at rest
  · simp at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨id, -, locals, put, assigned⟩ := rest
  have shift : ∀ (written reference : Value A),
      putLocal index (back written) middle.locals = some locals →
        assign destination reference { middle with locals, next := middle.next + 1 } =
          some next → ∀ entry, tally entry (values next) + weight entry value =
            tally entry (values middle) + weight entry written + weight entry reference := by
    intro written reference wrote set entry
    obtain ⟨pre, post, first, second⟩ := putLocal_split found wrote
    have moved : tally entry (values { middle with locals, next := middle.next + 1 }) +
        weight entry value = tally entry (values middle) + weight entry written := by
      simp only [values, first, second, tally_append, tally_cons, backs, plugged, weight_plug]
      omega
    rw [assign_tally set entry]
    omega
  rw [← middleHeld]
  unfold held
  cases kind with
  | mutable =>
      have counts := shift (.loan id) (.mutable id value) put assigned
      have l := counts (.loan, z); have m := counts (.mutable, z)
      have s := counts (.shared, z); have r := counts (.reserved, z)
      rw [weight_loan, weight_mutable] at l m s r
      omega
  | reserved =>
      have counts := shift (.shared id value) (.reserved id) put assigned
      have l := counts (.loan, z); have m := counts (.mutable, z)
      have s := counts (.shared, z); have r := counts (.reserved, z)
      rw [weight_shared, weight_reserved] at l m s r
      omega

/-- Under `KeepsIds`, a step drops no id. The invariant is not a premise. -/
theorem step_keeps {calls : Calls A} (keeps : KeepsIds calls) {instruction : Instruction}
    {context next : Context A} (stepped : step calls instruction context = some next)
    {z : LoanId} (member : z ∈ contextIds context) : z ∈ contextIds next := by
  cases instruction with
  | live statement index =>
      simp only [step] at stepped
      split at stepped
      · simp at stepped
      · simp only [Option.some.injEq] at stepped
        subst stepped
        exact mem_of_tally (fun entry => by simp [values, tally_cons, weight_bottom]) member
  | dead statement index =>
      exact mem_of_tally (fun entry => tally_perm entry
        (storageDead_keeps_values index context next stepped)) member
  | borrow statement destination kind place => exact mem_of_held (borrow_held stepped) member
  | call statement callee argument destination unwind =>
      obtain ⟨input, result, output, called, inputSame, nextSame⟩ := call_tally stepped
      exact mem_of_tally nextSame (keeps callee input result output called z
        (mem_of_tally inputSame member))
  | ret _ => simp [step] at stepped
  | unwind _ => simp [step] at stepped

/-- Under `KeepsIds`, a run drops no id. -/
theorem run_keeps {calls : Calls A} (keeps : KeepsIds calls) :
    ∀ (body : Body) {context last : Context A}, run calls body context = some last →
      ∀ z ∈ contextIds context, z ∈ contextIds last
  | [], _, _, ran => by
      simp only [run, Option.some.injEq] at ran
      exact fun z member => ran ▸ member
  | instruction :: rest, context, last, ran => by
      simp only [run, Option.bind_eq_some_iff] at ran
      obtain ⟨middle, stepped, ran⟩ := ran
      exact fun z member => run_keeps keeps rest ran z (step_keeps keeps stepped member)

/-! ## Dummies along steps -/

private theorem assign_dummies_length {destination : Nat} {value : Value A}
    {context next : Context A} (assigned : assign destination value context = some next) :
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

/-- `activate` keeps the number of dummies. -/
theorem activate_dummies {x : LoanId} {context next : Context A}
    (activated : activate x context = some next) :
    next.dummies.length = context.dummies.length := by
  unfold activate at activated
  simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at activated
  obtain ⟨⟨payload, middle⟩, first, rest⟩ := activated
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at rest
  obtain ⟨⟨_, last⟩, second, rfl⟩ := rest
  have one := congrArg (fun layout => layout.2.2.1) (rewriteUnique_sound first).choose_spec.2.2.1
  have two := congrArg (fun layout => layout.2.2.1) (rewriteUnique_sound second).choose_spec.2.2.1
  dsimp only
  simp only [shape] at one two
  omega

/-- An access keeps the number of dummies. -/
theorem access_dummies {place : Place} :
    ∀ (fuel : Nat) {context accessed : Context A} {value : Value A}
      {back : Value A → Value A} {index : Nat},
      access place fuel context = some (value, back, index, accessed) →
        accessed.dummies.length = context.dummies.length
  | 0, _, _, _, _, _, found => by simp [access] at found
  | fuel + 1, context, accessed, value, back, index, found => by
      simp only [access, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at found
      obtain ⟨old, -, result, -, rest⟩ := found
      cases result with
      | ready child rebuild =>
          simp only [Option.some.injEq, Prod.mk.injEq] at rest
          obtain ⟨rfl, rfl, rfl, rfl⟩ := rest
          rfl
      | activate id =>
          simp only [Option.bind_eq_some_iff] at rest
          obtain ⟨middle, activated, rest⟩ := rest
          exact (access_dummies fuel rest).trans (activate_dummies activated)

/-- Under `DummiesGrow`, a step never shrinks the dummies. -/
theorem step_dummies {calls : Calls A} (grow : DummiesGrow calls) {instruction : Instruction}
    {context next : Context A} (stepped : step calls instruction context = some next) :
    context.dummies.length ≤ next.dummies.length := by
  cases instruction with
  | live statement index =>
      simp only [step] at stepped
      split at stepped
      · simp at stepped
      · simp only [Option.some.injEq] at stepped
        subst stepped
        exact Nat.le_refl _
  | dead statement index =>
      simp only [step, storageDead, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
      obtain ⟨⟨value, locals⟩, -, rest⟩ := stepped
      split at rest <;> simp only [Option.pure_def, Option.some.injEq, reduceCtorEq] at rest
      all_goals (subst rest; simp)
  | borrow statement destination kind place =>
      simp only [step] at stepped
      unfold borrow at stepped
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
      obtain ⟨⟨value, back, index, middle⟩, accessed, rest⟩ := stepped
      have same := access_dummies 16 accessed
      split at rest
      · simp at rest
      split at rest
      · simp at rest
      · simp at rest
      simp only [Option.bind_eq_some_iff] at rest
      obtain ⟨id, -, locals, -, assigned⟩ := rest
      have := assign_dummies_length assigned
      dsimp only at this
      omega
  | call statement callee argument destination unwind =>
      simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at stepped
      obtain ⟨value, -, rest⟩ := stepped
      simp only [Option.ite_none_left_eq_some, Option.bind_eq_some_iff] at rest
      obtain ⟨-, locals, -, ⟨result, output⟩, called, assigned⟩ := rest
      have grows := grow callee _ result output called
      have count := assign_dummies_length assigned
      dsimp only at grows count
      omega
  | ret _ => simp [step] at stepped
  | unwind _ => simp [step] at stepped

/-- Under `DummiesGrow`, a run never shrinks the dummies. -/
theorem run_dummies {calls : Calls A} (grow : DummiesGrow calls) :
    ∀ (body : Body) {context last : Context A}, run calls body context = some last →
      context.dummies.length ≤ last.dummies.length
  | [], _, _, ran => by
      simp only [run, Option.some.injEq] at ran
      exact ran ▸ Nat.le_refl _
  | instruction :: rest, context, last, ran => by
      simp only [run, Option.bind_eq_some_iff] at ran
      obtain ⟨middle, stepped, ran⟩ := ran
      exact Nat.le_trans (step_dummies grow stepped) (run_dummies grow rest ran)

/-! ## Closure, law by law -/

/-- `MintsAbove` closes for every table. -/
theorem callOf_mints (table : Table) {calls : Calls A} (oracle : MintsAbove calls) :
    MintsAbove (callOf table calls) := by
  intro callee input result output called
  obtain ⟨init, last, ran, left⟩ := callOf_split called
  obtain ⟨grows, added⟩ := run_ids calls oracle init input last ran
  rw [leave_next left]
  refine ⟨grows, fun x member => added x ?_⟩
  exact mem_of_tally (first := result :: values output) (fun entry => (leave_tally left entry).symm)
    member

/-- `NoCopy` closes for every table. -/
theorem callOf_copy (table : Table) {calls : Calls A} (copy : NoCopy calls) :
    NoCopy (callOf table calls) := by
  intro callee input result output called pairs
  obtain ⟨init, last, ran, left⟩ := callOf_split called
  exact pairUnique_of_tally (leave_tally left) (pairUnique_run copy init pairs ran)

/-- `KeepsIds` closes for every table. -/
theorem callOf_keeps (table : Table) {calls : Calls A} (keeps : KeepsIds calls) :
    KeepsIds (callOf table calls) := by
  intro callee input result output called z member
  obtain ⟨init, last, ran, left⟩ := callOf_split called
  exact mem_of_tally (leave_tally left) (run_keeps keeps init ran z member)

/-- `DummiesGrow` closes for every table. -/
theorem callOf_grow (table : Table) {calls : Calls A} (grow : DummiesGrow calls) :
    DummiesGrow (callOf table calls) := by
  intro callee input result output called
  obtain ⟨init, last, ran, left⟩ := callOf_split called
  exact Nat.le_trans (run_dummies grow init ran) (leave_dummies left)

/-- Closure: the oracle of a body table under an oracle with the contract has the contract.
No premise on the bodies. -/
theorem contract_callOf (table : Table) {calls : Calls A} (contract : Contract calls) :
    Contract (callOf table calls) :=
  ⟨callOf_mints table contract.mints, callOf_copy table contract.copy,
    callOf_keeps table contract.keeps, callOf_grow table contract.grow⟩

/-- Every depth of a body table has the contract. -/
theorem contract_tableCalls (table : Table) : ∀ depth, Contract (tableCalls table depth : Calls A)
  | 0 => contract_empty
  | depth + 1 => contract_callOf table (contract_tableCalls table depth)

/-! ## The ledger for programs with calls from a body table -/

/-- Exact observation with calls from a body table. No premise. -/
theorem table_available_iff (table : Table) (depth : Nat) (root : Context A)
    (initial : List (Witness A)) (history : List Edge) (witness : Witness A) :
    witness ∈ available (tableCalls table depth) root initial history ↔
      Profile (tableCalls table depth) root initial history witness :=
  available_iff (contract_tableCalls table depth).silent root initial history witness

/-- One-shot law with calls from a body table: premises on the start context only. -/
theorem table_restored_once (table : Table) (depth : Nat) {root : Context A}
    (above : NextAbove root) (pairs : PairUnique (values root))
    {history later : List Edge} {context ended last : Context A} {x y : LoanId}
    {found : List Edge × Nat} (reached : walk (tableCalls table depth) root history = some context)
    (restored : endBorrow x context = some ended)
    (walked : walk (tableCalls table depth) ended later = some last)
    (first : originOf (tableCalls table depth) root history x = some found)
    (second : originOf (tableCalls table depth) root (history ++ [.finish x] ++ later) y =
      some found) :
    endBorrow y last = none :=
  restored_once (contract_tableCalls table depth).mints (contract_tableCalls table depth).copy
    above pairs reached restored walked first second

/-- The accounting partition with calls from a body table: premises on the start context
only. -/
theorem table_ledger_partition (table : Table) (depth : Nat) {root : Context A}
    (above : NextAbove root) (pairs : PairUnique (values root)) (history : List Edge)
    {context : Context A} (reached : walk (tableCalls table depth) root history = some context) :
    (∀ origin ∈ ledger (tableCalls table depth) root history,
      originRaw (tableCalls table depth) root origin ∉ contextIds context ∧
        (originRaw (tableCalls table depth) root origin).index < context.next) ∧
    (ledger (tableCalls table depth) root history).Nodup ∧
    (available (tableCalls table depth) root [] history).length = finishCount history ∧
    ∀ origin, MintedOrigin (tableCalls table depth) root history origin ↔
      Outstanding (tableCalls table depth) root history context origin ∨
        origin ∈ ledger (tableCalls table depth) root history :=
  ledger_partition (contract_tableCalls table depth).mints (contract_tableCalls table depth).copy
    (contract_tableCalls table depth).keeps above pairs history reached

/-- Occurrence exactness with calls from a body table: premises on the start context only. -/
theorem table_occurrence_exact (table : Table) (depth : Nat) {root : Context A}
    (above : NextAbove root) (pairs : PairUnique (values root)) {history : List Edge}
    {context : Context A} (reached : walk (tableCalls table depth) root history = some context) :
    (available (tableCalls table depth) root [] history).Nodup ∧
      (available (tableCalls table depth) root [] history).length = finishCount history ∧
      ∀ witness, witness ∈ available (tableCalls table depth) root [] history ↔
        Profile (tableCalls table depth) root [] history witness :=
  occurrence_exact (contract_tableCalls table depth).silent
    (contract_tableCalls table depth).mints (contract_tableCalls table depth).copy
    (contract_tableCalls table depth).keeps above pairs reached

/-! ## Nested histories -/

/-- A callee given as a history with end edges, then `leave`. Not a mirror construct. -/
def nestedCall (callee : List Edge) (calls : Calls A) : Calls A := fun _ input =>
  (walk calls input callee).bind leave

/-- `endBorrow` keeps the number of dummies. -/
theorem endBorrow_dummies {x : LoanId} {context next : Context A}
    (ended : endBorrow x context = some next) : next.dummies.length = context.dummies.length :=
  congrArg (fun layout => layout.2.2.1) (restoresOnce_shape (endBorrow_restoresOnce ended))

/-- A nested history keeps `DummiesGrow`, so a nested call is never a restoration step. -/
theorem nestedCall_grow (callee : List Edge) {calls : Calls A} (grow : DummiesGrow calls) :
    DummiesGrow (nestedCall callee calls) := by
  have walked : ∀ (history : List Edge) {context last : Context A},
      walk calls context history = some last → context.dummies.length ≤ last.dummies.length := by
    intro history
    induction history with
    | nil =>
        intro context last reached
        simp only [walk, Option.some.injEq] at reached
        exact reached ▸ Nat.le_refl _
    | cons edge rest induction =>
        intro context last reached
        simp only [walk, Option.bind_eq_some_iff] at reached
        obtain ⟨middle, applied, reached⟩ := reached
        refine Nat.le_trans ?_ (induction reached)
        cases edge with
        | instr instruction => exact step_dummies grow applied
        | finish x => exact Nat.le_of_eq (endBorrow_dummies applied).symm
  intro _ input result output called
  simp only [nestedCall, Option.bind_eq_some_iff] at called
  obtain ⟨last, reached, left⟩ := called
  exact Nat.le_trans (walked callee reached) (leave_dummies left)

/-- A nested history keeps `NoCopy`. -/
theorem nestedCall_copy (callee : List Edge) {calls : Calls A} (copy : NoCopy calls) :
    NoCopy (nestedCall callee calls) := by
  intro _ input result output called pairs
  simp only [nestedCall, Option.bind_eq_some_iff] at called
  obtain ⟨last, reached, left⟩ := called
  exact pairUnique_of_tally (leave_tally left) (pairUnique_walk copy callee pairs reached)

/-- The caller context of the ending call: two active pairs, the second one passed. -/
def endRoot : Context Nat :=
  { locals := [(1, .mutable ⟨0⟩ (.atom 5)), (2, .mutable ⟨1⟩ (.atom 6)), (3, .bottom)],
    callers := [], dummies := [], roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 2 }

/-- The callee history: it ends the caller borrow `⟨0⟩`, then reborrows through its argument. -/
def endCallee : List Edge :=
  [.instr (.live 0 0), .finish ⟨0⟩, .instr (.borrow 1 0 .mutable (.deref (.local 1)))]

/-- The call edge of the caller. -/
def endEdge : Edge := .instr (.call 0 0 2 3 [])

/-- The callee input of the call edge. -/
def endInput : Context Nat :=
  { locals := [(1, .mutable ⟨1⟩ (.atom 6))],
    callers := [[(1, .mutable ⟨0⟩ (.atom 5)), (2, .bottom), (3, .bottom)]],
    dummies := [], roots := [.loan ⟨0⟩, .loan ⟨1⟩], next := 2 }

/-- The callee output of the call edge: the frame popped, `⟨0⟩` gone. -/
def endCallOut : Context Nat :=
  { locals := [(1, .bottom), (2, .bottom), (3, .bottom)], callers := [],
    dummies := [.mutable ⟨1⟩ (.loan ⟨2⟩), .bottom], roots := [.atom 5, .loan ⟨1⟩], next := 3 }

/-- The caller context after the call edge. -/
def endOut : Context Nat :=
  { locals := [(1, .bottom), (2, .bottom), (3, .mutable ⟨2⟩ (.atom 6))], callers := [],
    dummies := [.bottom, .mutable ⟨1⟩ (.loan ⟨2⟩), .bottom],
    roots := [.atom 5, .loan ⟨1⟩], next := 3 }

/-- A callee that ends a caller borrow keeps `NoCopy` and `RestoresNone` and fails `KeepsIds`.
The restoration of `⟨0⟩` is no edge of the caller history, so the observer does not see it: the
origin of `⟨0⟩` is minted, not outstanding and not restored. -/
theorem ending_call_breaks_keeps :
    NoCopy (nestedCall endCallee (emptyCalls : Calls Nat)) ∧
      RestoresNone (nestedCall endCallee (emptyCalls : Calls Nat)) ∧
      ¬ KeepsIds (nestedCall endCallee (emptyCalls : Calls Nat)) ∧
      NextAbove endRoot ∧ PairUnique (values endRoot) ∧
      walk (nestedCall endCallee emptyCalls) endRoot [endEdge] = some endOut ∧
      MintedOrigin (nestedCall endCallee emptyCalls) endRoot [endEdge] ([], 0) ∧
      ¬ Outstanding (nestedCall endCallee emptyCalls) endRoot [endEdge] endOut ([], 0) ∧
      ledger (nestedCall endCallee emptyCalls) endRoot [endEdge] = [] := by
  refine ⟨nestedCall_copy endCallee contract_empty.copy,
    restoresNone_of_dummiesGrow (nestedCall_grow endCallee contract_empty.grow),
    fun keeps => ?_, fun x member => ?_, pairUniqueB_iff.mp rfl, rfl,
    ⟨0, Nat.zero_le _, endRoot, rfl, ⟨0⟩, holds_iff.mp rfl, rfl⟩, ?_, rfl⟩
  · exact absurd (holds_iff.mpr (keeps 0 endInput _ endCallOut rfl ⟨0⟩ (holds_iff.mp rfl)))
      (by decide)
  · have below := List.all_eq_true.mp
      (show (contextIds endRoot).all (fun y => decide (y.index < 2)) = true from rfl) x member
    simpa [endRoot] using below
  · rintro ⟨x, member, found⟩
    have raw : x = ⟨0⟩ := originOf_raw found
    subst raw
    simp [endOut, contextIds, values, idsList, ids] at member

/-! ## A program with a call -/

/-- The callee: it takes a mutable borrow in local `1`, reborrows its content (a write through
the borrow: the content becomes a loan) and returns the reborrow. -/
def demoBody : Body := [.live 0 0, .borrow 1 0 .mutable (.deref (.local 1)), .ret 2]

/-- The table: callee `0` is `demoBody`. -/
def demoTable : Table
  | 0 => some demoBody
  | _ => none

/-- Calls one level deep. -/
def demoCalls : Calls Nat := tableCalls demoTable 1

/-- The start context: one atom and two empty locals. -/
def demoRoot : Context Nat :=
  { locals := [(1, .atom 5), (2, .bottom), (3, .bottom)], callers := [], dummies := [],
    roots := [], next := 0 }

/-- Borrow local `1`, pass the borrow to callee `0`, end the returned reborrow, end the borrow. -/
def demoHistory : List Edge :=
  [.instr (.borrow 0 2 .mutable (.local 1)), .instr (.call 1 0 2 3 []), .finish ⟨1⟩,
    .finish ⟨0⟩]

/-- The context at the end of the history. -/
def demoLast : Context Nat :=
  { locals := [(1, .atom 5), (2, .bottom), (3, .bottom)], callers := [],
    dummies := [.bottom, .bottom, .bottom, .bottom], roots := [], next := 2 }

/-- The start context has the invariant and `NextAbove`. -/
theorem demo_start : NextAbove demoRoot ∧ PairUnique (values demoRoot) :=
  ⟨fun _ member => by simp [demoRoot, contextIds, values, idsList, ids] at member,
    pairUniqueB_iff.mp rfl⟩

/-- The history is admitted, and the observer holds two restorations of the atom `5`: the
reborrow minted inside the callee and the caller borrow. -/
theorem demo_walk :
    walk demoCalls demoRoot demoHistory = some demoLast ∧
      (available demoCalls demoRoot [] demoHistory).map (fun witness => witness.1) =
        [(demoHistory.take 2, 0), (demoHistory.take 1, 0)] :=
  ⟨rfl, rfl⟩

/-- Exact observation, instantiated. -/
theorem demo_available_iff (witness : Witness Nat) :
    witness ∈ available demoCalls demoRoot [] demoHistory ↔
      Profile demoCalls demoRoot [] demoHistory witness :=
  table_available_iff demoTable 1 demoRoot [] demoHistory witness

/-- The one-shot law, instantiated: after the caller borrow ends, no later end on the path
restores its origin again. -/
theorem demo_restored_once {later : List Edge} {last : Context Nat} {y : LoanId}
    (walked : walk demoCalls demoLast later = some last)
    (second : originOf demoCalls demoRoot (demoHistory ++ later) y =
      some (demoHistory.take 1, 0)) :
    endBorrow y last = none :=
  table_restored_once demoTable 1 demo_start.1 demo_start.2 (history := demoHistory.take 3)
    (x := ⟨0⟩) rfl rfl walked rfl second

/-- The accounting partition, instantiated. -/
theorem demo_ledger_partition :
    (∀ origin ∈ ledger demoCalls demoRoot demoHistory,
      originRaw demoCalls demoRoot origin ∉ contextIds demoLast ∧
        (originRaw demoCalls demoRoot origin).index < demoLast.next) ∧
    (ledger demoCalls demoRoot demoHistory).Nodup ∧
    (available demoCalls demoRoot [] demoHistory).length = finishCount demoHistory ∧
    ∀ origin, MintedOrigin demoCalls demoRoot demoHistory origin ↔
      Outstanding demoCalls demoRoot demoHistory demoLast origin ∨
        origin ∈ ledger demoCalls demoRoot demoHistory :=
  table_ledger_partition demoTable 1 demo_start.1 demo_start.2 demoHistory demo_walk.1

/-- Occurrence exactness, instantiated: two entries, no repeat, exactly the profile. -/
theorem demo_occurrence_exact :
    (available demoCalls demoRoot [] demoHistory).Nodup ∧
      (available demoCalls demoRoot [] demoHistory).length = 2 ∧
      ∀ witness, witness ∈ available demoCalls demoRoot [] demoHistory ↔
        Profile demoCalls demoRoot [] demoHistory witness := by
  obtain ⟨nodup, length, exact⟩ :=
    table_occurrence_exact demoTable 1 demo_start.1 demo_start.2 demo_walk.1
  exact ⟨nodup, length.trans rfl, exact⟩

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Contract' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Contract

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Contract.silent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Contract.silent

/-- info: 'Minerva.Verification.Issy.BorrowLoans.emptyCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.emptyCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contract_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contract_empty

/-- info: 'Minerva.Verification.Issy.BorrowLoans.leave_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.leave_eq

/-- info: 'Minerva.Verification.Issy.BorrowLoans.leave_tally' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.leave_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.leave_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.leave_next

/-- info: 'Minerva.Verification.Issy.BorrowLoans.leave_dummies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.leave_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.execute_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.execute_split

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Table' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Table

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf

/-- info: 'Minerva.Verification.Issy.BorrowLoans.tableCalls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.tableCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf_split

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_of_tally' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_of_tally

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mem_of_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mem_of_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.activate_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.activate_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.access_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.access_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.borrow_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.borrow_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.step_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.step_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.run_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.run_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.activate_dummies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.activate_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.access_dummies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.access_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.step_dummies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.step_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.run_dummies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.run_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf_mints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf_mints

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf_copy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.callOf_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.callOf_grow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contract_callOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contract_callOf

/-- info: 'Minerva.Verification.Issy.BorrowLoans.contract_tableCalls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.contract_tableCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.table_available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.table_available_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.table_restored_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.table_restored_once

/-- info: 'Minerva.Verification.Issy.BorrowLoans.table_ledger_partition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.table_ledger_partition

/-- info: 'Minerva.Verification.Issy.BorrowLoans.table_occurrence_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.table_occurrence_exact

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nestedCall' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nestedCall

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_dummies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_dummies

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nestedCall_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nestedCall_grow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nestedCall_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nestedCall_copy

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endCallee' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endCallee

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endEdge

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endInput' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endInput

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endCallOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endCallOut

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endOut' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endOut

/-- info: 'Minerva.Verification.Issy.BorrowLoans.ending_call_breaks_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.ending_call_breaks_keeps

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoBody

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoTable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoTable

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoCalls' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoHistory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoHistory

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demoLast' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demoLast

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_start

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_walk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_walk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_available_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_available_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_restored_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_restored_once

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_ledger_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_ledger_partition

/-- info: 'Minerva.Verification.Issy.BorrowLoans.demo_occurrence_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.demo_occurrence_exact
