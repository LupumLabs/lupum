import Minerva.Verification.Issy.BorrowLoanIdentity

/-! Loan origins along interpreter histories.

A raw `LoanId` is a lookup key. This module gives each loan an origin: the edge prefix of the
history through its mint edge and the ordinal `x.index - c.next` in that edge, where `c` is the
context before the edge. An id of the start context has the empty prefix and the ordinal
`x.index`. The namespace is a certified input; the module does not allocate it.

An `Edge` is one transition label: a non-final instruction or the end of one borrow. The
interpreter is deterministic, so the start context and the edge list fix the run (`walk`). Two
alternatives of a fork have distinct edges. `Mints c c' x` states that `x` is new at an edge:
its index is in `[c.next, c'.next)`, `c'` holds it and `c` does not. `originOf` takes the last
such edge. `Minted` is the same fact as evidence, and a `LoanOrigin` must carry it, so a raw id
alone does not give one (`minted_nil_iff`, `no_origin_without_mint`).

Results. `endBorrow` adds no id and keeps `next` (`endBorrow_ids`). `NextAbove` (every id is
below `next`) holds after each step under `MintsAbove calls`, after `endBorrow`, and along a
walk. Every origin that `originOf` returns has mint evidence (`originOf_minted`), and its raw
id is the lookup id (`originOf_raw`). So `originOf` is injective across all histories of one
start context (`originOf_injective`); `NextAbove` is not needed for it. Under `MintsAbove`,
every id of the reached context has an origin (`originOf_live`). Under `MintsAbove` and
`NextAbove` of the start context, later edges and forks do not change the origin of an id
that the reached context holds (`originOf_stable_live`, `originOf_fork`).

Pins. Two alternatives of a fork mint `⟨0⟩` with distinct origins
(`fork_same_raw_distinct_origins`). Without `NextAbove` one path reuses the raw id `⟨1⟩` for two
loans with distinct origins, so stability fails (`reuse_without_nextAbove`).

Boundary. `MintsAbove calls` is a stated hypothesis. Ids are raw data of the mirror; Aeneas
generated code has no loan ids. `LoanId`, `fresh`, `hasId`, `endBorrow` and `restore` are
unchanged. This module imports only `BorrowLoanIdentity`.
-/

namespace Minerva.Verification.Issy.BorrowLoans

variable {A : Type}

open BorrowOrigins (Instruction BorrowKind Place)

/-! ## Ids through `endBorrow` and `NextAbove` -/

/-- A successful `endBorrow` adds no id and keeps `next`. -/
theorem endBorrow_ids {id : LoanId} {context next : Context A}
    (ended : endBorrow id context = some next) :
    contextIds next ⊆ contextIds context ∧ next.next = context.next := by
  unfold endBorrow at ended
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ended
  obtain ⟨⟨value, middle⟩, first, rest⟩ := ended
  split at rest
  · simp at rest
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at rest
  obtain ⟨⟨_, last⟩, second, rfl⟩ := rest
  obtain ⟨valueIds, middleIds, middleNext⟩ := rewriteUnique_ids (extra := [])
    (by
      intro old replacement found edited
      cases old <;> simp only [reduceCtorEq] at edited
      split at edited
      · simp only [Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        exact ⟨by simp [ids], fun x member => by simp [ids, member]⟩
      · simp at edited)
    context middle value first
  obtain ⟨-, lastIds, lastNext⟩ := rewriteUnique_ids (extra := ids value)
    (by
      intro old replacement found edited
      cases old <;> simp only [reduceCtorEq] at edited
      split at edited
      · simp only [Option.some.injEq, Prod.mk.injEq] at edited
        obtain ⟨rfl, rfl⟩ := edited
        exact ⟨List.subset_append_right _ _, List.Subset.refl _⟩
      · simp at edited)
    middle last _ second
  refine ⟨fun x member => ?_, lastNext.trans middleNext⟩
  rcases List.mem_append.mp (lastIds member) with old | new
  · simpa using middleIds old
  · exact valueIds new

/-- Every id of the context is below `next`. -/
def NextAbove (context : Context A) : Prop :=
  ∀ x ∈ contextIds context, x.index < context.next

/-- Under `MintsAbove`, one step keeps `NextAbove`. -/
theorem nextAbove_step (calls : Calls A) (oracle : MintsAbove calls) (instruction : Instruction)
    {context next : Context A} (above : NextAbove context)
    (stepped : step calls instruction context = some next) : NextAbove next := by
  obtain ⟨grows, added⟩ := step_ids calls oracle instruction context next stepped
  intro x member
  rcases added x member with old | ⟨-, high⟩
  · exact Nat.lt_of_lt_of_le (above x old) grows
  · exact high

/-- `endBorrow` keeps `NextAbove`. -/
theorem nextAbove_endBorrow {id : LoanId} {context next : Context A} (above : NextAbove context)
    (ended : endBorrow id context = some next) : NextAbove next := by
  obtain ⟨kept, same⟩ := endBorrow_ids ended
  intro x member
  rw [same]
  exact above x (kept member)

/-! ## Edges and histories -/

/-- One transition label: a non-final instruction or the end of the borrow `id`. -/
inductive Edge where
  | instr (instruction : Instruction)
  | finish (id : LoanId)

/-- The interpreter transition of an edge. -/
def Edge.apply (calls : Calls A) : Edge → Context A → Option (Context A)
  | .instr instruction, context => step calls instruction context
  | .finish id, context => endBorrow id context

/-- The run of an edge list from a context; `none` when one edge is refused. -/
def walk (calls : Calls A) : Context A → List Edge → Option (Context A)
  | context, [] => some context
  | context, edge :: rest => (edge.apply calls context).bind (walk calls · rest)

/-- A walk along two lists is the walk along the first, then the second. -/
theorem walk_append (calls : Calls A) : ∀ (context : Context A) (first second : List Edge),
    walk calls context (first ++ second) = (walk calls context first).bind (walk calls · second)
  | _, [], _ => rfl
  | context, edge :: rest, second => by
      simp only [List.cons_append, walk]
      cases edge.apply calls context with
      | none => rfl
      | some middle => exact walk_append calls middle rest second

/-- Under `MintsAbove`, an edge adds only ids in `[context.next, next.next)`. -/
theorem apply_ids (calls : Calls A) (oracle : MintsAbove calls) {edge : Edge}
    {context next : Context A} (applied : edge.apply calls context = some next) :
    context.next ≤ next.next ∧ ∀ x ∈ contextIds next,
      x ∈ contextIds context ∨ (context.next ≤ x.index ∧ x.index < next.next) := by
  cases edge with
  | instr instruction => exact step_ids calls oracle instruction context next applied
  | finish id =>
      obtain ⟨kept, same⟩ := endBorrow_ids applied
      exact ⟨Nat.le_of_eq same.symm, fun x member => Or.inl (kept member)⟩

/-- Under `MintsAbove`, a walk keeps `NextAbove` and does not decrease `next`. -/
theorem nextAbove_walk (calls : Calls A) (oracle : MintsAbove calls) :
    ∀ (history : List Edge) (context next : Context A), NextAbove context →
      walk calls context history = some next → NextAbove next ∧ context.next ≤ next.next
  | [], context, next, above, walked => by
      simp only [walk, Option.some.injEq] at walked
      subst walked
      exact ⟨above, Nat.le_refl _⟩
  | edge :: rest, context, next, above, walked => by
      simp only [walk, Option.bind_eq_some_iff] at walked
      obtain ⟨middle, applied, walked⟩ := walked
      obtain ⟨grows, added⟩ := apply_ids calls oracle applied
      have middleAbove : NextAbove middle := by
        intro x member
        rcases added x member with old | ⟨-, high⟩
        · exact Nat.lt_of_lt_of_le (above x old) grows
        · exact high
      obtain ⟨last, lastGrows⟩ :=
        nextAbove_walk calls oracle rest middle next middleAbove walked
      exact ⟨last, Nat.le_trans grows lastGrows⟩

/-! ## Mints and origins -/

/-- Membership of an id as a Boolean test through the decidable equality of `LoanId`. -/
def holds (x : LoanId) (list : List LoanId) : Bool := list.any fun y => decide (y = x)

/-- `holds` decides membership. -/
theorem holds_iff {x : LoanId} {list : List LoanId} : holds x list = true ↔ x ∈ list := by
  simp [holds]

/-- The id `x` is new at the edge from `before` to `after`. -/
def Mints (before after : Context A) (x : LoanId) : Prop :=
  before.next ≤ x.index ∧ x.index < after.next ∧ x ∈ contextIds after ∧
    x ∉ contextIds before

/-- The Boolean test of `Mints`. -/
def mints (before after : Context A) (x : LoanId) : Bool :=
  decide (before.next ≤ x.index) && decide (x.index < after.next) &&
    holds x (contextIds after) && !holds x (contextIds before)

/-- `mints` decides `Mints`. -/
theorem mints_iff {before after : Context A} {x : LoanId} :
    mints before after x = true ↔ Mints before after x := by
  simp only [mints, Mints, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← holds_iff, Bool.not_eq_true, and_assoc]

/-- Mint evidence for an origin: an id of the start context, or an id new at the last edge of
the prefix, at the given ordinal above `next` before that edge. -/
inductive Minted (calls : Calls A) (root : Context A) : List Edge → Nat → Prop
  | root {ordinal : Nat} :
      (⟨ordinal⟩ : LoanId) ∈ contextIds root → Minted calls root [] ordinal
  | edge {pre : List Edge} {edge : Edge} {before after : Context A} {ordinal : Nat} :
      walk calls root pre = some before → edge.apply calls before = some after →
      Mints before after ⟨before.next + ordinal⟩ → Minted calls root (pre ++ [edge]) ordinal

/-- A loan origin: a namespace, the edge prefix through the mint edge, the ordinal in that edge,
and the mint evidence. There is no constructor from a raw id alone. -/
structure LoanOrigin (calls : Calls A) (root : Context A) where
  space : Nat
  mint : List Edge
  ordinal : Nat
  minted : Minted calls root mint ordinal

/-- `next` before the mint edge; `0` for the start context. -/
def mintBase (calls : Calls A) (root : Context A) : List Edge → Nat
  | [] => 0
  | edge :: rest => ((walk calls root (edge :: rest).dropLast).map Context.next).getD 0

/-- The base of a mint prefix is `next` after the prefix without its last edge. -/
theorem mintBase_snoc (calls : Calls A) (root : Context A) (pre : List Edge) (edge : Edge) :
    mintBase calls root (pre ++ [edge]) = ((walk calls root pre).map Context.next).getD 0 := by
  cases pre with
  | nil => rfl
  | cons head tail =>
      simp only [List.cons_append, mintBase]
      rw [← List.cons_append, List.dropLast_concat]

/-- The raw lookup id of an origin. -/
def LoanOrigin.raw {calls : Calls A} {root : Context A} (origin : LoanOrigin calls root) :
    LoanId :=
  ⟨mintBase calls root origin.mint + origin.ordinal⟩

/-- An origin with the empty prefix needs the id in the start context. -/
theorem minted_nil_iff {calls : Calls A} {root : Context A} {ordinal : Nat} :
    Minted calls root [] ordinal ↔ (⟨ordinal⟩ : LoanId) ∈ contextIds root := by
  constructor
  · intro minted
    generalize empty : ([] : List Edge) = prefixEdges at minted
    cases minted with
    | root held => exact held
    | edge => simp at empty
  · exact Minted.root

/-- The raw id of every origin is held right after its mint edge. -/
theorem LoanOrigin.raw_held {calls : Calls A} {root : Context A} (origin : LoanOrigin calls root) :
    ∃ context, walk calls root origin.mint = some context ∧
      origin.raw ∈ contextIds context := by
  obtain ⟨_, mint, ordinal, minted⟩ := origin
  cases minted with
  | root held => exact ⟨root, rfl, by simpa [LoanOrigin.raw, mintBase] using held⟩
  | @edge pre edge before after _ reached applied fresh =>
      refine ⟨after, by rw [walk_append, reached]; simpa [walk] using applied, ?_⟩
      simpa [LoanOrigin.raw, mintBase_snoc, reached] using fresh.2.2.1

/-- The origin search from `before` along `rest`, after the prefix `done`: the last edge where
`x` is new. -/
def originFrom (calls : Calls A) (x : LoanId) :
    List Edge → Context A → List Edge → Option (List Edge × Nat)
  | _, _, [] => none
  | done, before, edge :: rest =>
      match edge.apply calls before with
      | none => none
      | some after =>
          (originFrom calls x (done ++ [edge]) after rest).or
            (if mints before after x then some (done ++ [edge], x.index - before.next) else none)

/-- The origin data of `x` along `history`: the last mint edge, else the start context. -/
def originOf (calls : Calls A) (root : Context A) (history : List Edge) (x : LoanId) :
    Option (List Edge × Nat) :=
  (originFrom calls x [] root history).or
    (if holds x (contextIds root) then some ([], x.index) else none)

private theorem originFrom_sound (calls : Calls A) (root : Context A) (x : LoanId) :
    ∀ (rest done : List Edge) (before : Context A) (found : List Edge × Nat),
      walk calls root done = some before → originFrom calls x done before rest = some found →
        ∃ pre edge middle after, found.1 = pre ++ [edge] ∧ walk calls root pre = some middle ∧
          edge.apply calls middle = some after ∧ Mints middle after x ∧
            found.2 = x.index - middle.next
  | [], _, _, _, _, searched => by simp [originFrom] at searched
  | edge :: rest, done, before, found, reached, searched => by
      simp only [originFrom] at searched
      cases applied : edge.apply calls before with
      | none => simp [applied] at searched
      | some after =>
          simp only [applied] at searched
          rcases Option.or_eq_some_iff.mp searched with later | ⟨-, here⟩
          · exact originFrom_sound calls root x rest (done ++ [edge]) after found
              (by rw [walk_append, reached]; simpa [walk] using applied) later
          · split at here
            · rename_i new
              simp only [Option.some.injEq] at here
              subst here
              exact ⟨done, edge, before, after, rfl, reached, applied, mints_iff.mp new, rfl⟩
            · simp at here

/-- Every origin that `originOf` returns has mint evidence. -/
theorem originOf_minted {calls : Calls A} {root : Context A} {history : List Edge}
    {x : LoanId} {found : List Edge × Nat}
    (searched : originOf calls root history x = some found) :
    Minted calls root found.1 found.2 ∧ x = ⟨mintBase calls root found.1 + found.2⟩ := by
  unfold originOf at searched
  rcases Option.or_eq_some_iff.mp searched with later | ⟨-, here⟩
  · obtain ⟨pre, edge, middle, after, first, reached, applied, new, second⟩ :=
      originFrom_sound calls root x history [] root found rfl later
    have sum : middle.next + found.2 = x.index := by rw [second]; have := new.1; omega
    rw [first]
    refine ⟨Minted.edge reached applied (by rw [sum]; exact new), ?_⟩
    rw [mintBase_snoc, reached]
    cases x
    simp only [Option.map_some, Option.getD_some] at sum ⊢
    rw [sum]
  · split at here
    · rename_i held
      simp only [Option.some.injEq] at here
      subst here
      exact ⟨Minted.root (holds_iff.mp held), by simp [mintBase]⟩
    · simp at here

/-- The raw id is a function of the origin data. -/
theorem originOf_raw {calls : Calls A} {root : Context A} {history : List Edge} {x : LoanId}
    {found : List Edge × Nat} (searched : originOf calls root history x = some found) :
    x = ⟨mintBase calls root found.1 + found.2⟩ :=
  (originOf_minted searched).2

/-- A certified origin from a successful search, in a given namespace. -/
def certify {calls : Calls A} {root : Context A} {history : List Edge} {x : LoanId}
    {found : List Edge × Nat} (space : Nat)
    (searched : originOf calls root history x = some found) : LoanOrigin calls root :=
  ⟨space, found.1, found.2, (originOf_minted searched).1⟩

/-- A certified origin has the searched id as its raw id. -/
theorem certify_raw {calls : Calls A} {root : Context A} {history : List Edge} {x : LoanId}
    {found : List Edge × Nat} (space : Nat)
    (searched : originOf calls root history x = some found) :
    (certify space searched).raw = x :=
  (originOf_raw searched).symm

/-- Equal origin data give equal raw ids, on any two histories of one start context. -/
theorem originOf_injective {calls : Calls A} {root : Context A} {first second : List Edge}
    {x y : LoanId} {found : List Edge × Nat} (left : originOf calls root first x = some found)
    (right : originOf calls root second y = some found) : x = y :=
  (originOf_raw left).trans (originOf_raw right).symm

private theorem originFrom_below (calls : Calls A) (oracle : MintsAbove calls) (x : LoanId) :
    ∀ (rest done : List Edge) (before : Context A), x.index < before.next →
      originFrom calls x done before rest = none
  | [], _, _, _ => rfl
  | edge :: rest, done, before, below => by
      simp only [originFrom]
      cases applied : edge.apply calls before with
      | none => rfl
      | some after =>
          have grows := (apply_ids calls oracle applied).1
          have old : mints before after x = false := by
            cases test : mints before after x
            · rfl
            · have := (mints_iff.mp test).1; omega
          simp only [originFrom_below calls oracle x rest (done ++ [edge]) after (by omega), old,
            Bool.false_eq_true, ↓reduceIte, Option.none_or]

private theorem originFrom_append (calls : Calls A) (x : LoanId) :
    ∀ (first second done : List Edge) (before : Context A),
      originFrom calls x done before (first ++ second) =
        match walk calls before first with
        | none => originFrom calls x done before first
        | some middle =>
            (originFrom calls x (done ++ first) middle second).or
              (originFrom calls x done before first)
  | [], second, done, before => by simp [walk, originFrom]
  | edge :: rest, second, done, before => by
      simp only [List.cons_append, originFrom, walk]
      cases applied : edge.apply calls before with
      | none => rfl
      | some after =>
          simp only [Option.bind_some]
          rw [originFrom_append calls x rest second (done ++ [edge]) after]
          cases walk calls after rest with
          | none => rfl
          | some middle => simp [Option.or_assoc]

/-- Under `MintsAbove`, an id below `next` of the reached context keeps its origin in every
extension. -/
theorem originOf_stable {calls : Calls A} (oracle : MintsAbove calls) {root context : Context A}
    {history : List Edge} (extension : List Edge) {x : LoanId}
    (reached : walk calls root history = some context) (below : x.index < context.next) :
    originOf calls root (history ++ extension) x = originOf calls root history x := by
  unfold originOf
  rw [originFrom_append, reached]
  simp [originFrom_below calls oracle x extension _ context below]

/-- Under `MintsAbove` and `NextAbove root`, an id that the reached context holds keeps its
origin in every extension. -/
theorem originOf_stable_live {calls : Calls A} (oracle : MintsAbove calls)
    {root context : Context A}
    (above : NextAbove root) {history : List Edge} (extension : List Edge) {x : LoanId}
    (reached : walk calls root history = some context) (live : x ∈ contextIds context) :
    originOf calls root (history ++ extension) x = originOf calls root history x :=
  originOf_stable oracle extension reached
    ((nextAbove_walk calls oracle history root context above reached).1 x live)

/-- Two continuations of one history give an id of the reached context the same origin. -/
theorem originOf_fork {calls : Calls A} (oracle : MintsAbove calls) {root context : Context A}
    (above : NextAbove root) {history : List Edge} (left right : List Edge) {x : LoanId}
    (reached : walk calls root history = some context) (live : x ∈ contextIds context) :
    originOf calls root (history ++ left) x = originOf calls root (history ++ right) x := by
  rw [originOf_stable_live oracle above left reached live,
    originOf_stable_live oracle above right reached live]

private theorem originFrom_live (calls : Calls A) (oracle : MintsAbove calls) (x : LoanId) :
    ∀ (rest done : List Edge) (before last : Context A), walk calls before rest = some last →
      x ∈ contextIds last → x ∉ contextIds before →
        (originFrom calls x done before rest).isSome
  | [], _, before, last, walked, live, absent => by
      simp only [walk, Option.some.injEq] at walked
      subst walked
      exact absurd live absent
  | edge :: rest, done, before, last, walked, live, absent => by
      simp only [walk, Option.bind_eq_some_iff] at walked
      obtain ⟨after, applied, walked⟩ := walked
      simp only [originFrom, applied]
      by_cases held : x ∈ contextIds after
      · rcases (apply_ids calls oracle applied).2 x held with old | ⟨low, high⟩
        · exact absurd old absent
        · have new : mints before after x = true := mints_iff.mpr ⟨low, high, held, absent⟩
          simp [new, Option.or_some]
      · have later := originFrom_live calls oracle x rest (done ++ [edge]) after last walked
          live held
        cases searched : originFrom calls x (done ++ [edge]) after rest with
        | none => simp [searched] at later
        | some found => simp

/-- Under `MintsAbove`, every id of the reached context has an origin. -/
theorem originOf_live {calls : Calls A} (oracle : MintsAbove calls) {root context : Context A}
    {history : List Edge} {x : LoanId} (reached : walk calls root history = some context)
    (live : x ∈ contextIds context) : (originOf calls root history x).isSome := by
  unfold originOf
  by_cases start : x ∈ contextIds root
  · simp [holds_iff.mpr start, Option.or_some]
  · have later := originFrom_live calls oracle x history [] root context reached live start
    cases searched : originFrom calls x [] root history with
    | none => simp [searched] at later
    | some found => simp

/-! ## Pins -/

/-- The oracle that refuses every call. -/
def refuseCalls : Calls Nat := fun _ _ => none

/-- The refusing oracle satisfies `MintsAbove`. -/
theorem refuseCalls_mintsAbove : MintsAbove refuseCalls := by
  intro _ _ _ _ called
  simp [refuseCalls] at called

/-- One atom and two empty locals; no loan. -/
def forkRoot : Context Nat :=
  { locals := [(1, .atom 5), (2, .bottom), (3, .bottom)], callers := [], dummies := [],
    roots := [], next := 0 }

/-- Borrow local 1 into local 2. -/
def forkLeft : Edge := .instr (.borrow 0 2 .mutable (.local 1))

/-- Borrow local 1 into local 3. -/
def forkRight : Edge := .instr (.borrow 0 3 .mutable (.local 1))

/-- Two alternatives of one fork mint the raw id `⟨0⟩`; their origins differ. -/
theorem fork_same_raw_distinct_origins :
    NextAbove forkRoot ∧
    (∃ context, walk refuseCalls forkRoot [forkLeft] = some context ∧
      ⟨0⟩ ∈ contextIds context) ∧
    (∃ context, walk refuseCalls forkRoot [forkRight] = some context ∧
      ⟨0⟩ ∈ contextIds context) ∧
    originOf refuseCalls forkRoot [forkLeft] ⟨0⟩ = some ([forkLeft], 0) ∧
    originOf refuseCalls forkRoot [forkRight] ⟨0⟩ = some ([forkRight], 0) ∧
    ([forkLeft], 0) ≠ ([forkRight], 0) := by
  refine ⟨fun x member => by simp [contextIds, forkRoot, values, idsList, ids] at member,
    ⟨_, rfl, holds_iff.mp rfl⟩, ⟨_, rfl, holds_iff.mp rfl⟩, rfl, rfl, ?_⟩
  simp [forkLeft, forkRight]

/-- No origin with the empty prefix exists for a raw id that the start context does not hold. -/
theorem no_origin_without_mint : ¬ Minted refuseCalls forkRoot [] 0 := by
  rw [minted_nil_iff]
  intro member
  simp [contextIds, forkRoot, values, idsList, ids] at member

/-- A start context that holds `⟨1⟩` with `next = 0`: `NextAbove` fails. -/
def reuseRoot : Context Nat :=
  { locals := [(1, .mutable ⟨1⟩ (.atom 7)), (2, .atom 5), (3, .bottom), (4, .atom 6),
      (5, .bottom)], callers := [], dummies := [], roots := [.loan ⟨1⟩], next := 0 }

/-- End `⟨1⟩`, then borrow twice; the second borrow mints `⟨1⟩` again. -/
def reusePath : List Edge :=
  [.finish ⟨1⟩, .instr (.borrow 0 3 .mutable (.local 2)),
    .instr (.borrow 0 5 .mutable (.local 4))]

/-- Without `NextAbove`, one path holds the raw id `⟨1⟩` for two loans with distinct origins. -/
theorem reuse_without_nextAbove :
    ¬ NextAbove reuseRoot ∧ ⟨1⟩ ∈ contextIds reuseRoot ∧
    (∃ context, walk refuseCalls reuseRoot reusePath = some context ∧
      ⟨1⟩ ∈ contextIds context) ∧
    originOf refuseCalls reuseRoot [] ⟨1⟩ = some ([], 1) ∧
    originOf refuseCalls reuseRoot ([] ++ reusePath) ⟨1⟩ = some (reusePath, 0) ∧
    (([] : List Edge), 1) ≠ (reusePath, 0) := by
  refine ⟨fun above => ?_, holds_iff.mp rfl, ⟨_, rfl, holds_iff.mp rfl⟩, rfl, rfl, by simp⟩
  have := above ⟨1⟩ (holds_iff.mp rfl)
  simp [reuseRoot] at this

end Minerva.Verification.Issy.BorrowLoans

/-- info: 'Minerva.Verification.Issy.BorrowLoans.endBorrow_ids' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.endBorrow_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.NextAbove' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.NextAbove

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nextAbove_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nextAbove_step

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nextAbove_endBorrow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nextAbove_endBorrow

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Edge

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Edge.apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Edge.apply

/-- info: 'Minerva.Verification.Issy.BorrowLoans.walk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.walk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.walk_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.walk_append

/-- info: 'Minerva.Verification.Issy.BorrowLoans.apply_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.apply_ids

/-- info: 'Minerva.Verification.Issy.BorrowLoans.nextAbove_walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.nextAbove_walk

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holds' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holds

/-- info: 'Minerva.Verification.Issy.BorrowLoans.holds_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.holds_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Mints' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Mints

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mints' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mints

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mints_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mints_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.Minted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.Minted

/-- info: 'Minerva.Verification.Issy.BorrowLoans.LoanOrigin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.LoanOrigin

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mintBase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mintBase

/-- info: 'Minerva.Verification.Issy.BorrowLoans.mintBase_snoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.mintBase_snoc

/-- info: 'Minerva.Verification.Issy.BorrowLoans.LoanOrigin.raw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.LoanOrigin.raw

/-- info: 'Minerva.Verification.Issy.BorrowLoans.minted_nil_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.minted_nil_iff

/-- info: 'Minerva.Verification.Issy.BorrowLoans.LoanOrigin.raw_held' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.LoanOrigin.raw_held

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originFrom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originFrom

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_minted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_minted

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_raw

/-- info: 'Minerva.Verification.Issy.BorrowLoans.certify' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.certify

/-- info: 'Minerva.Verification.Issy.BorrowLoans.certify_raw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.certify_raw

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_injective

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_stable

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_stable_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_stable_live

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_fork

/-- info: 'Minerva.Verification.Issy.BorrowLoans.originOf_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.originOf_live

/-- info: 'Minerva.Verification.Issy.BorrowLoans.refuseCalls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.refuseCalls

/-- info: 'Minerva.Verification.Issy.BorrowLoans.refuseCalls_mintsAbove' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.refuseCalls_mintsAbove

/-- info: 'Minerva.Verification.Issy.BorrowLoans.forkRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.forkRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.forkLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.forkLeft

/-- info: 'Minerva.Verification.Issy.BorrowLoans.forkRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.forkRight

/-- info: 'Minerva.Verification.Issy.BorrowLoans.fork_same_raw_distinct_origins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.fork_same_raw_distinct_origins

/-- info: 'Minerva.Verification.Issy.BorrowLoans.no_origin_without_mint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.no_origin_without_mint

/-- info: 'Minerva.Verification.Issy.BorrowLoans.reuseRoot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.reuseRoot

/-- info: 'Minerva.Verification.Issy.BorrowLoans.reusePath' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.reusePath

/-- info: 'Minerva.Verification.Issy.BorrowLoans.reuse_without_nextAbove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BorrowLoans.reuse_without_nextAbove
