import Minerva.Transition.PairedRowBudget
import Minerva.Transition.FixedCapHistory
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

/-! # Compressed replay of typed priced words

The three fields retain selected return maxima, exposure to every actual row,
and exact terminal reasons. Composition stores its finite result eagerly.
-/

namespace Minerva.Transition.PricedWordSummary

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory

universe i j
variable {I : Interface.{i}} {p : Pricing I} {v u w : I.View}

/-- Equality for the keys of the exact priced table. -/
class Keys (I : Interface.{i}) where
  state : (v : I.View) → DecidableEq (I.State v)
  stateHash : (v : I.View) → Hashable (I.State v)
  response : {v : I.View} → (a : I.Command v) → DecidableEq (I.Response a)
  terminal : DecidableEq I.Terminal
  terminalHash : Hashable I.Terminal

attribute [implicit_reducible] Keys.state Keys.stateHash Keys.response Keys.terminal Keys.terminalHash
attribute [instance] Keys.state Keys.stateHash Keys.response Keys.terminal Keys.terminalHash

/-- The concrete effect keeps every attained amount before taking maxima. -/
structure Effect (I : Interface.{i}) (v u : I.View) where
  returns : I.State v → I.State u → Nat → Prop
  exposed : I.State v → Nat → Prop
  reason : I.State v → I.Terminal → Prop

def Effect.identity : Effect I v v where
  returns s t k := s = t ∧ k = 0
  exposed _ _ := False
  reason _ _ := False

def Effect.edge (p : Pricing I) (a : I.Command v) (r : I.Response a) : Effect I v (I.next r) where
  returns s t k := p.priced s a (.inl ⟨r, t⟩) k
  exposed s k := ∃ o, p.priced s a o k
  reason s z := ∃ k, p.priced s a (.inr z) k

def Effect.comp (A : Effect I v u) (B : Effect I u w) : Effect I v w where
  returns s t k := ∃ m a b, A.returns s m a ∧ B.returns m t b ∧ k = a + b
  exposed s k := A.exposed s k ∨ ∃ m a b, A.returns s m a ∧ B.exposed m b ∧ k = a + b
  reason s z := A.reason s z ∨ ∃ m a, A.returns s m a ∧ B.reason m z

def Effect.apply (A : Effect I v u) (b : Nat) (F : Residual I v) : Residual I u where
  history t k := ∃ s past fee, F.history s past ∧ A.returns s t fee ∧ k = past + fee
  seen z := F.seen z ∨ ∃ s past, F.history s past ∧ A.reason s z
  priorWithin := F.priorWithin ∧ ∀ s past, F.history s past →
    ∀ fee, A.exposed s fee → past + fee ≤ b

inductive Word (I : Interface.{i}) : I.View → I.View → Type i where
  | nil {v : I.View} : Word I v v
  | edge {v : I.View} (a : I.Command v) (r : I.Response a) : Word I v (I.next r)
  | append {v u w : I.View} : Word I v u → Word I u w → Word I v w

def Word.length : {v u : I.View} → Word I v u → Nat
  | _, _, .nil => 0
  | _, _, .edge .. => 1
  | _, _, .append A B => A.length + B.length

def Word.query : {v u : I.View} → Word I v u → Query I u → Query I v
  | _, _, .nil, q => q
  | _, _, .edge a r, q => .follow a r q
  | _, _, .append A B, q => A.query (B.query q)

def Word.effect (p : Pricing I) : {v u : I.View} → Word I v u → Effect I v u
  | _, _, .nil => Effect.identity
  | _, _, .edge a r => Effect.edge p a r
  | _, _, .append A B => (A.effect p).comp (B.effect p)

private def Maximum (P : Nat → Prop) (x : Option Nat) : Prop :=
  (∀ k, x = some k → P k) ∧ (∀ k, P k → ∃ j, x = some j ∧ k ≤ j)

private theorem maxList {P : Nat → Prop} (xs : List Nat) (listed : ∀ k, k ∈ xs ↔ P k) :
    Maximum P xs.max? := by
  refine ⟨fun k h => (listed k).1 (List.max?_mem h), ?_⟩
  intro k hk
  have mem := (listed k).2 hk
  obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem mem)
  exact ⟨j, hit, by simpa [hit] using (List.le_max?_getD_of_mem (k := j) mem)⟩

private theorem maximum_or {P Q : Nat → Prop} {x y : Option Nat}
    (hx : Maximum P x) (hy : Maximum Q y) :
    Maximum (fun k => P k ∨ Q k) (x.toList ++ y.toList).max? := by
  have h := maxList (P := fun k => x = some k ∨ y = some k) (x.toList ++ y.toList)
    (fun _ => by simp only [List.mem_append, Option.mem_toList])
  constructor
  · intro k hk
    exact (h.1 k hk).elim (fun e => Or.inl (hx.1 k e)) (fun e => Or.inr (hy.1 k e))
  · intro k hk
    obtain ⟨j, hj, le⟩ : ∃ j, (x = some j ∨ y = some j) ∧ k ≤ j := by
      rcases hk with hk | hk
      · obtain ⟨j, hit, le⟩ := hx.2 k hk
        exact ⟨j, Or.inl hit, le⟩
      · obtain ⟨j, hit, le⟩ := hy.2 k hk
        exact ⟨j, Or.inr hit, le⟩
    obtain ⟨m, hm, bound⟩ := h.2 j hj
    exact ⟨m, hm, Nat.le_trans le bound⟩

/-- Candidate sums for a finite max-plus product. Absence contributes no candidate. -/
def weightedTotals {S : Type j} (xs : List S) (x y : S → Option Nat) : List Nat :=
  xs.flatMap fun s => x s |>.toList.flatMap fun a => (y s).toList.map (a + ·)

private theorem maximum_from_pairs {S : Type j} {P Q : S → Nat → Prop} {x y : S → Option Nat}
    (hx : ∀ s, Maximum (P s) (x s)) (hy : ∀ s, Maximum (Q s) (y s))
    {peak : Option Nat}
    (h : Maximum (fun k => ∃ s a b, x s = some a ∧ y s = some b ∧ k = a + b) peak) :
    Maximum (fun k => ∃ s a b, P s a ∧ Q s b ∧ k = a + b) peak := by
  constructor
  · intro k hit
    obtain ⟨s, a, b, ha, hb, rfl⟩ := h.1 k hit
    exact ⟨s, a, b, (hx s).1 a ha, (hy s).1 b hb, rfl⟩
  · rintro k ⟨s, a, b, ha, hb, rfl⟩
    obtain ⟨a', ha', ale⟩ := (hx s).2 a ha
    obtain ⟨b', hb', ble⟩ := (hy s).2 b hb
    obtain ⟨j, hit, le⟩ := h.2 (a' + b') ⟨s, a', b', ha', hb', rfl⟩
    exact ⟨j, hit, Nat.le_trans (Nat.add_le_add ale ble) le⟩

private theorem maximum_totals {S : Type j} (xs : List S) (complete : ∀ s, s ∈ xs)
    {P Q : S → Nat → Prop} {x y : S → Option Nat}
    (hx : ∀ s, Maximum (P s) (x s)) (hy : ∀ s, Maximum (Q s) (y s)) :
    Maximum (fun k => ∃ s a b, P s a ∧ Q s b ∧ k = a + b) (weightedTotals xs x y).max? := by
  apply maximum_from_pairs hx hy
  apply maxList
  intro k
  simp only [weightedTotals, List.mem_flatMap, Option.mem_toList, List.mem_map]
  constructor
  · rintro ⟨s, _, a, ha, b, hb, rfl⟩
    exact ⟨s, a, b, ha, hb, rfl⟩
  · rintro ⟨s, a, b, ha, hb, rfl⟩
    exact ⟨s, complete s, a, ha, b, hb, rfl⟩

private theorem maximum_unique {P : Nat → Prop} {x y : Option Nat}
    (hx : Maximum P x) (hy : Maximum P y) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      obtain ⟨_, impossible, _⟩ := hx.2 b (hy.1 b rfl)
      cases impossible
  | some a =>
    obtain ⟨b, hit, le⟩ := hy.2 a (hx.1 a rfl)
    obtain ⟨c, same, ge⟩ := hx.2 b (hy.1 b hit)
    obtain rfl := Option.some.inj same
    rw [hit, Nat.le_antisymm le ge]

private theorem maximum_present (x : Option Nat) : Maximum (fun k => x = some k) x :=
  ⟨fun _ h => h, fun k h => ⟨k, h, Nat.le_refl k⟩⟩

private theorem support_maximum {P : Nat → Prop} {x : Option Nat} (h : Maximum P x) :
    x.isSome = true ↔ ∃ k, P k := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, h.1 k hk⟩, fun ⟨k, hk⟩ =>
    let ⟨j, hj, _⟩ := h.2 k hk; ⟨j, hj⟩⟩

private theorem bound_maximum {P : Nat → Prop} {x : Option Nat} (h : Maximum P x) (b : Nat) :
    x.all (fun k => decide (k ≤ b)) = true ↔ ∀ k, P k → k ≤ b := by
  simp only [Option.all_eq_true, decide_eq_true_eq]
  exact ⟨fun bound k hk => let ⟨j, hj, le⟩ := h.2 k hk; Nat.le_trans le (bound j hj),
    fun bound k hit => bound k (h.1 k hit)⟩

structure Cell (I : Interface.{i}) [Keys I] (u : I.View) where
  returns : Std.HashMap (I.State u) Nat
  exposed : Option Nat
  reasons : List I.Terminal

/-- Indexed rows prevent powers from retaining nested recomputation closures. -/
structure Summary (I : Interface.{i}) [Keys I] (v u : I.View) where
  cells : Std.HashMap (I.State v) (Cell I u)

variable [Keys I]

/-- The sparse summary at a source. An absent cell has no observations. -/
def Summary.cell (A : Summary I v u) (s : I.State v) : Cell I u :=
  A.cells.getD s ⟨∅, none, []⟩

private def Cell.returnAt (row : Cell I u) (t : I.State u) : Option Nat :=
  row.returns[t]?

private theorem Cell.mem_returns (row : Cell I u) (t : I.State u) (fee : Nat) :
    (t, fee) ∈ row.returns.toList ↔ row.returnAt t = some fee :=
  Std.HashMap.mem_toList_iff_getElem?_eq_some

def Summary.returns (A : Summary I v u) (s : I.State v) (t : I.State u) : Option Nat :=
  (A.cell s).returnAt t

def Summary.exposed (A : Summary I v u) (s : I.State v) : Option Nat :=
  (A.cell s).exposed

def Summary.reasons (A : Summary I v u) (s : I.State v) : List I.Terminal :=
  (A.cell s).reasons

private def indexRows {S : Type i} {A : Type j} [DecidableEq S] [Hashable S]
    (xs : List S) (f : S → A) : Std.HashMap S A :=
  xs.foldr (fun s rows => rows.insert s (f s)) ∅

private theorem getD_indexRows {S : Type i} {A : Type j} [DecidableEq S] [Hashable S] (xs : List S)
    (f : S → A) (s : S) (fallback : A) (h : s ∈ xs) : (indexRows xs f).getD s fallback = f s := by
  induction xs with
  | nil => contradiction
  | cons t rest ih =>
    change ((indexRows rest f).insert t (f t)).getD s fallback = f s
    by_cases same : t = s
    · subst t
      simp
    · rw [Std.HashMap.getD_insert, beq_eq_false_iff_ne.2 same]
      exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm same))

def Summary.Correct (A : Summary I v u) (E : Effect I v u) : Prop :=
  (∀ s t, Maximum (E.returns s t) (A.returns s t)) ∧
  (∀ s, Maximum (E.exposed s) (A.exposed s)) ∧
  (∀ s z, z ∈ A.reasons s ↔ E.reason s z)

def Summary.identity (T : Table p) : Summary I v v :=
  ⟨indexRows (T.states v) fun s => ⟨(∅ : Std.HashMap _ _).insert s 0, none, []⟩⟩

theorem Summary.identity_correct (T : Table p) :
    (Summary.identity (v := v) T).Correct Effect.identity := by
  have cells (s : I.State v) : (Summary.identity T).cell s =
      ⟨(∅ : Std.HashMap _ _).insert s 0, none, []⟩ :=
    getD_indexRows _ _ _ _ (T.allStates s)
  refine ⟨fun s t => ?_, fun s => ?_, fun s z => ?_⟩
  · simp only [Summary.returns, cells, Cell.returnAt, Std.HashMap.getElem?_insert, beq_iff_eq,
      Std.HashMap.getElem?_empty]
    by_cases same : s = t
    · subst t
      simp [Effect.identity, Maximum]
    · simp [Effect.identity, Maximum, same]
  · simp [Summary.exposed, cells, Maximum, Effect.identity]
  · simp [Summary.reasons, cells, Effect.identity]

/-- The largest fee among all actual rows of a command, including terminal rows. -/
def commandExposure (T : Table p) (a : I.Command v) (s : I.State v) : Option Nat :=
  ((T.rows s a).map Prod.snd).max?

private def collectReasons (xs : List I.Terminal) : List I.Terminal :=
  (Std.HashSet.ofList xs).toList

private theorem mem_collectReasons (xs : List I.Terminal) (z : I.Terminal) :
    z ∈ collectReasons xs ↔ z ∈ xs := by
  simp only [collectReasons, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

/-- The exact terminal reasons among all actual rows of a command. -/
def commandReasons (T : Table p) (a : I.Command v) (s : I.State v) : List I.Terminal :=
  collectReasons ((T.rows s a).filterMap fun
    | (.inr z, _) => some z
    | (.inl _, _) => none)

omit [Keys I] in
private theorem commandExposure_correct (T : Table p) (a : I.Command v) (s : I.State v) :
    Maximum (fun k => ∃ o, p.priced s a o k) (commandExposure T a s) := by
  apply maxList
  intro k
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨o, fee⟩, h, rfl⟩
    exact ⟨o, (T.exactRow ..).1 h⟩
  · rintro ⟨o, h⟩
    exact ⟨(o, k), (T.exactRow ..).2 h, rfl⟩

theorem commandReasons_correct (T : Table p) (a : I.Command v) (s : I.State v)
    (z : I.Terminal) : z ∈ commandReasons T a s ↔ ∃ k, p.priced s a (.inr z) k := by
  simp only [commandReasons, mem_collectReasons, List.mem_filterMap]
  constructor
  · rintro ⟨⟨o, k⟩, h, eq⟩
    cases o with
    | inl _ => cases eq
    | inr z' =>
      obtain rfl := Option.some.inj eq
      exact ⟨k, (T.exactRow ..).1 h⟩
  · rintro ⟨k, h⟩
    exact ⟨(.inr z, k), (T.exactRow ..).2 h, rfl⟩

private def selectedArrivals (T : Table p) (a : I.Command v) (r : I.Response a)
    (s : I.State v) : List (I.State (I.next r) × Nat) :=
  (T.rows s a).filterMap fun (o, fee) => (reachedState r o).map (·, fee)

private theorem mem_selectedArrivals (T : Table p) (a : I.Command v) (r : I.Response a)
    (s : I.State v) (t : I.State (I.next r)) (k : Nat) :
    (t, k) ∈ selectedArrivals T a r s ↔ p.priced s a (.inl ⟨r, t⟩) k := by
  simp only [selectedArrivals, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨o, fee⟩, listed, t', got, key⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj key
    obtain rfl := (reachedState_eq_some r o _).1 got
    exact (T.exactRow ..).1 listed
  · intro priced
    exact ⟨(.inl ⟨r, t⟩, k), (T.exactRow ..).2 priced, t,
      (reachedState_eq_some r _ t).2 rfl, rfl⟩

private def edgeCell (T : Table p) (a : I.Command v) (r : I.Response a)
    (s : I.State v) : Cell I (I.next r) :=
  ⟨arrivalIndex (selectedArrivals T a r s), commandExposure T a s, commandReasons T a s⟩

def Summary.edge (T : Table p) (a : I.Command v) (r : I.Response a) : Summary I v (I.next r) :=
  ⟨indexRows (T.states v) (edgeCell T a r)⟩

theorem Summary.edge_correct (T : Table p) (a : I.Command v) (r : I.Response a) :
    (Summary.edge T a r).Correct (Effect.edge p a r) := by
  have cells (s : I.State v) : (Summary.edge T a r).cell s = edgeCell T a r s :=
    getD_indexRows _ _ _ _ (T.allStates s)
  refine ⟨fun s t => ?_, fun s => ?_, fun s z => ?_⟩
  · simp only [Summary.returns, cells, Cell.returnAt, edgeCell]
    have m := arrivalIndex_maxima (selectedArrivals T a r s) t
    exact ⟨fun k h => (mem_selectedArrivals ..).1 (m.1 k h),
      fun k h => m.2 k ((mem_selectedArrivals ..).2 h)⟩
  · simpa only [Summary.exposed, cells, edgeCell, Effect.edge] using commandExposure_correct T a s
  · simpa only [Summary.reasons, cells, edgeCell, Effect.edge] using commandReasons_correct T a s z

theorem Summary.edge_exposed (T : Table p) (a : I.Command v) (r : I.Response a) (s : I.State v) :
    (Summary.edge T a r).exposed s = commandExposure T a s :=
  congrArg Cell.exposed (getD_indexRows _ _ _ _ (T.allStates s))

theorem Summary.edge_reasons (T : Table p) (a : I.Command v) (r : I.Response a) (s : I.State v) :
    (Summary.edge T a r).reasons s = commandReasons T a s :=
  congrArg Cell.reasons (getD_indexRows _ _ _ _ (T.allStates s))

/-- Index the entries of a sparse relation by a chosen key. -/
def indexBy {A : Type i} {B : Type j} [DecidableEq B] [Hashable B] (entries : List A)
    (key : A → B) : Std.HashMap B (List A) :=
  entries.foldr (fun x index => index.alter (key x) fun found => some (x :: found.getD [])) ∅

theorem mem_indexBy_iff {A : Type i} {B : Type j} [DecidableEq B] [Hashable B]
    (entries : List A) (key : A → B) (a : A) (b : B) :
    a ∈ (indexBy entries key).getD b [] ↔ a ∈ entries ∧ key a = b := by
  induction entries with
  | nil => simp [indexBy]
  | cons x tail ih =>
    change a ∈ ((indexBy tail key).alter (key x) fun found => some (x :: found.getD [])).getD b [] ↔ _
    by_cases same : key x = b
    · subst b
      rw [Std.HashMap.getD_alter_self, Option.getD_some, ← Std.HashMap.getD_eq_getD_getElem?]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | old)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr old.1, old.2⟩
      · rintro ⟨rfl | old, eq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨old, eq⟩
    · rw [Std.HashMap.getD_alter, beq_eq_false_iff_ne.2 same]
      simp only [Bool.false_eq_true, if_false, ih, List.mem_cons]
      exact ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun ⟨hit, eq⟩ =>
        ⟨hit.resolve_left (fun equal => same (equal ▸ eq)), eq⟩⟩

section CommandBatch

variable {a : I.Command v} [Hashable (I.Response a)]

private abbrev TaggedTarget (a : I.Command v) := Σ r : I.Response a, I.State (I.next r)

local instance taggedTargetDecidableEq : DecidableEq (TaggedTarget a) :=
  @Sigma.instDecidableEqSigma _ _ (inferInstance : DecidableEq (I.Response a)) (fun r => Keys.state (I.next r))

local instance taggedTargetHash : Hashable (TaggedTarget a) where
  hash x := mixHash (hash x.1) ((Keys.stateHash (I := I) (I.next x.1)).hash x.2)

/-- One sparse command summary. Returning peaks are grouped by their actual
reply tag. Exposure and stopped reasons are shared by every declared reply. -/
structure CommandBatch (a : I.Command v) [Hashable (I.Response a)] where
  returning : Std.HashMap (I.Response a) (List ((I.State v × TaggedTarget a) × Nat))
  exposed : List (I.State v × Nat)
  stopped : List (I.State v × I.Terminal)

private def allCommandRows (T : Table p) (a : I.Command v) :
    List (I.State v × List (Outcome a × Nat)) := (T.states v).map fun s => (s, T.rows s a)

private def taggedFees (rows : List (I.State v × List (Outcome a × Nat))) :
    List ((I.State v × TaggedTarget a) × Nat) :=
  rows.flatMap fun (s, cell) => cell.filterMap fun
    | (.inl delivered, fee) => some ((s, delivered), fee)
    | (.inr _, _) => none

omit [Keys I] in
private theorem mem_taggedFees (T : Table p) (a : I.Command v) (s : I.State v)
    (target : TaggedTarget a) (fee : Nat) :
    ((s, target), fee) ∈ taggedFees (allCommandRows T a) ↔ p.priced s a (.inl target) fee := by
  simp only [taggedFees, allCommandRows, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨source, cell⟩, ⟨_, _, same⟩, ⟨outcome, amount⟩, listed, hit⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    cases outcome with
    | inl delivered =>
      obtain ⟨pair, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      exact (T.exactRow ..).1 listed
    | inr reason => cases hit
  · intro exact
    exact ⟨(s, T.rows s a), ⟨s, T.allStates s, rfl⟩, (.inl target, fee), (T.exactRow ..).2 exact, rfl⟩

private def replyOf (entry : (I.State v × TaggedTarget a) × Nat) : I.Response a := entry.1.2.1

/-- Index the attained return maxima once, retaining full-row observations separately. -/
def CommandBatch.prepare (T : Table p) (a : I.Command v) [Hashable (I.Response a)] : CommandBatch a :=
  let rows := allCommandRows T a
  let maxima := arrivalIndex (taggedFees rows)
  ⟨indexBy maxima.toList replyOf,
    rows.filterMap fun (s, cell) => ((cell.map Prod.snd).max?).map (s, ·),
    rows.flatMap fun (s, cell) => cell.filterMap fun
      | (.inl _, _) => none
      | (.inr z, _) => some (s, z)⟩

/-- Read only the attained return entries of the selected reply. -/
def CommandBatch.reply (batch : CommandBatch a) (r : I.Response a) :
    List (I.State v × I.State (I.next r) × Nat) :=
  (batch.returning.getD r []).filterMap fun ((s, target), fee) =>
    (reachedState r (.inl target)).map fun t => (s, t, fee)

theorem CommandBatch.mem_reply (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (r : I.Response a) (s : I.State v) (t : I.State (I.next r)) (fee : Nat) :
    (s, t, fee) ∈ (CommandBatch.prepare T a).reply r ↔ (Summary.edge T a r).returns s t = some fee := by
  let maxima := arrivalIndex (taggedFees (allCommandRows T a))
  have lookup : maxima[(s, (⟨r, t⟩ : TaggedTarget a))]? = (Summary.edge T a r).returns s t := by
    apply maximum_unique _ ((Summary.edge_correct T a r).1 s t)
    have attained := arrivalIndex_maxima (taggedFees (allCommandRows T a)) (s, (⟨r, t⟩ : TaggedTarget a))
    exact ⟨fun k hit => (mem_taggedFees ..).1 (attained.1 k hit),
      fun k hit => attained.2 k ((mem_taggedFees ..).2 hit)⟩
  simp only [CommandBatch.reply, CommandBatch.prepare, List.mem_filterMap,
    mem_indexBy_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨⟨source, target⟩, amount⟩, ⟨listed, _⟩, u, reached, same⟩
    obtain ⟨sourceEq, tail⟩ := Prod.mk.inj same
    obtain ⟨stateEq, amountEq⟩ := Prod.mk.inj tail
    change source = s at sourceEq
    change amount = fee at amountEq
    subst source; subst u; subst amount
    have exact : target = ⟨r, t⟩ := Sum.inl.inj ((reachedState_eq_some r (.inl target) t).1 reached)
    subst target
    exact lookup.symm.trans (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 listed)
  · intro reached
    exact ⟨((s, ⟨r, t⟩), fee), ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.2 (lookup.trans reached), rfl⟩,
      t, (reachedState_eq_some r _ t).2 rfl, rfl⟩

theorem CommandBatch.mem_exposed (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (s : I.State v) (fee : Nat) :
    (s, fee) ∈ (CommandBatch.prepare T a).exposed ↔ commandExposure T a s = some fee := by
  simp only [CommandBatch.prepare, allCommandRows, List.mem_filterMap, List.mem_map,
    Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨source, cell⟩, ⟨_, _, row⟩, k, hit, same⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj row
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact hit
  · intro hit
    exact ⟨(s, T.rows s a), ⟨s, T.allStates s, rfl⟩, fee, hit, rfl⟩

theorem CommandBatch.mem_stopped (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (s : I.State v) (z : I.Terminal) :
    (s, z) ∈ (CommandBatch.prepare T a).stopped ↔ z ∈ commandReasons T a s := by
  rw [commandReasons_correct]
  simp only [CommandBatch.prepare, allCommandRows, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨source, cell⟩, ⟨_, _, row⟩, ⟨outcome, fee⟩, listed, equal⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj row
    cases outcome with
    | inl delivered => cases equal
    | inr reason =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj equal)
      exact ⟨fee, (T.exactRow ..).1 listed⟩
  · rintro ⟨fee, exact⟩
    exact ⟨(s, T.rows s a), ⟨s, T.allStates s, rfl⟩, (.inr z, fee), (T.exactRow ..).2 exact, rfl⟩

end CommandBatch

-- Fold each attained path into its target maximum without building a list of
-- composed paths. The fold equality below connects this to the row index.
private def accumulateReturns {M S : Type i} [DecidableEq S] [Hashable S]
    (reached : List (M × Nat)) (outgoing : M → Std.HashMap S Nat) : Std.HashMap S Nat :=
  reached.foldl (fun index (m, past) =>
    (outgoing m).fold (fun index t fee =>
      let total := past + fee
      index.alter t fun peak => some (peak.elim total (max total))) index) ∅

private theorem accumulateReturns_eq {M S : Type i} [DecidableEq S] [Hashable S]
    (reached : List (M × Nat)) (outgoing : M → Std.HashMap S Nat) :
    accumulateReturns reached outgoing = arrivalIndex
      (reached.flatMap fun (m, past) => (outgoing m).toList.map
        fun (t, fee) => (t, past + fee)).reverse := by
  simp only [accumulateReturns, arrivalIndex, Std.HashMap.fold_eq_foldl_toList, List.foldr_reverse,
    List.foldl_flatMap, List.foldl_map]

private theorem accumulated_maximum {M S : Type i} [DecidableEq S] [Hashable S]
    (reached : List (M × Nat)) (outgoing : M → Std.HashMap S Nat) (t : S) :
    Maximum (fun k => ∃ m past fee, (m, past) ∈ reached ∧
      (outgoing m)[t]? = some fee ∧ k = past + fee) ((accumulateReturns reached outgoing)[t]?) := by
  let paths := (reached.flatMap fun (m, past) => (outgoing m).toList.map
    fun (t, fee) => (t, past + fee)).reverse
  have listed (k : Nat) : (t, k) ∈ paths ↔ ∃ m past fee, (m, past) ∈ reached ∧
      (outgoing m)[t]? = some fee ∧ k = past + fee := by
    simp only [paths, List.mem_reverse, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨m, past⟩, hreach, ⟨q, fee⟩, hedge, equal⟩
      cases equal
      exact ⟨m, past, fee, hreach, Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hedge, rfl⟩
    · rintro ⟨m, past, fee, hreach, hedge, rfl⟩
      exact ⟨(m, past), hreach, (t, fee), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hedge, rfl⟩
  rw [accumulateReturns_eq]
  have maxima := arrivalIndex_maxima paths t
  exact ⟨fun k h => (listed k).1 (maxima.1 k h), fun k h => maxima.2 k ((listed k).2 h)⟩

private def exposedTotals {M : Type i} (reached : List (M × Nat)) (fees : M → Option Nat) :
    List Nat :=
  reached.filterMap fun (m, past) => (fees m).map (past + ·)

private theorem mem_exposedTotals {M : Type i} (reached : List (M × Nat))
    (fees : M → Option Nat) (k : Nat) : k ∈ exposedTotals reached fees ↔
      ∃ m past fee, (m, past) ∈ reached ∧ fees m = some fee ∧ k = past + fee := by
  simp only [exposedTotals, List.mem_filterMap, Prod.exists, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, past, hm, fee, hf, rfl⟩
    exact ⟨m, past, fee, hm, hf, rfl⟩
  · rintro ⟨m, past, fee, hm, hf, rfl⟩
    exact ⟨m, past, hm, fee, hf, rfl⟩

private def gatherReasons {M : Type i} (reached : List (M × Nat))
    (outgoing : M → List I.Terminal) (prior : List I.Terminal) : List I.Terminal :=
  (reached.foldl (fun seen (m, _) => seen.insertMany (outgoing m))
    (Std.HashSet.ofList prior)).toList

private theorem mem_gatherReasons {M : Type i} (reached : List (M × Nat))
    (outgoing : M → List I.Terminal) (prior : List I.Terminal) (z : I.Terminal) :
    z ∈ gatherReasons reached outgoing prior ↔
      z ∈ prior ∨ ∃ m k, (m, k) ∈ reached ∧ z ∈ outgoing m := by
  have folded (seen : Std.HashSet I.Terminal) :
      z ∈ reached.foldl (fun seen (m, _) => seen.insertMany (outgoing m)) seen ↔
        z ∈ seen ∨ ∃ m k, (m, k) ∈ reached ∧ z ∈ outgoing m := by
    induction reached generalizing seen with
    | nil => simp
    | cons head tail ih =>
      obtain ⟨m, k⟩ := head
      simp only [List.foldl_cons, ih, Std.HashSet.mem_insertMany_list, List.contains_iff_mem]
      constructor
      · rintro ((old | here) | ⟨n, j, later, hit⟩)
        · exact Or.inl old
        · exact Or.inr ⟨m, k, List.mem_cons_self, here⟩
        · exact Or.inr ⟨n, j, List.mem_cons_of_mem _ later, hit⟩
      · rintro (old | ⟨n, j, listed, hit⟩)
        · exact Or.inl (Or.inl old)
        · rcases List.mem_cons.1 listed with same | later
          · cases same
            exact Or.inl (Or.inr hit)
          · exact Or.inr ⟨n, j, later, hit⟩
  simp only [gatherReasons, Std.HashSet.mem_toList, folded, Std.HashSet.mem_ofList,
    List.contains_iff_mem]

private def composeCell (left : Cell I u) (B : Summary I u w) : Cell I w :=
  let reached := left.returns.toList
  ⟨accumulateReturns reached (fun m => (B.cell m).returns),
    (left.exposed.toList ++ (exposedTotals reached B.exposed).max?.toList).max?,
    gatherReasons reached B.reasons left.reasons⟩

/-- Compose directly over the reached return maps. Exposure and reasons use
the same reached states even if none of their rows return. -/
def Summary.comp (T : Table p) (A : Summary I v u) (B : Summary I u w) : Summary I v w :=
  ⟨indexRows (T.states v) fun s => composeCell (A.cell s) B⟩

private theorem cell_comp (T : Table p) (A : Summary I v u) (B : Summary I u w)
    (s : I.State v) : (A.comp T B).cell s = composeCell (A.cell s) B :=
  getD_indexRows _ _ _ _ (T.allStates s)

theorem Summary.comp_correct (T : Table p) {A : Summary I v u} {B : Summary I u w}
    {E : Effect I v u} {F : Effect I u w} (hA : A.Correct E) (hB : B.Correct F) :
    (A.comp T B).Correct (E.comp F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t
    change Maximum ((E.comp F).returns s t) (((A.comp T B).cell s).returnAt t)
    rw [cell_comp]
    apply maximum_from_pairs (hA.1 s) (fun m => hB.1 m t)
    simpa only [Cell.mem_returns, Summary.returns, composeCell, Cell.returnAt] using
      accumulated_maximum (A.cell s).returns.toList (fun m => (B.cell m).returns) t
  · intro s
    change Maximum ((E.comp F).exposed s) ((A.comp T B).cell s).exposed
    rw [cell_comp]
    apply maximum_or (hA.2.1 s)
    apply maximum_from_pairs (hA.1 s) hB.2.1
    apply maxList
    intro k
    simp only [mem_exposedTotals, Cell.mem_returns, Summary.returns]
  · intro s z
    change z ∈ ((A.comp T B).cell s).reasons ↔ _
    rw [cell_comp]
    change z ∈ gatherReasons (A.cell s).returns.toList B.reasons (A.reasons s) ↔ _
    simp only [Effect.comp, mem_gatherReasons, hA.2.2]
    apply or_congr_right
    constructor
    · rintro ⟨m, k, hit, hz⟩
      have reached := ((A.cell s).mem_returns m k).1 hit
      exact ⟨m, k, (hA.1 s m).1 k reached, (hB.2.2 m z).1 hz⟩
    · rintro ⟨m, k, reached, hz⟩
      obtain ⟨j, hit, _⟩ := (hA.1 s m).2 k reached
      exact ⟨m, j, ((A.cell s).mem_returns m j).2 hit, (hB.2.2 m z).2 hz⟩

def Word.summarize (T : Table p) : {v u : I.View} → Word I v u → Summary I v u
  | _, _, .nil => Summary.identity T
  | _, _, .edge a r => Summary.edge T a r
  | _, _, .append A B => (A.summarize T).comp T (B.summarize T)

theorem Word.summarize_correct (T : Table p) (W : Word I v u) :
    (W.summarize T).Correct (W.effect p) := by
  induction W with
  | nil => exact Summary.identity_correct T
  | edge a r => exact Summary.edge_correct T a r
  | append _ _ hA hB => exact Summary.comp_correct T hA hB

omit [Keys I] in
private theorem apply_identity (b : Nat) (F : Residual I v) :
    (Effect.identity : Effect I v v).apply b F = F := by
  cases F
  simp [Effect.apply, Effect.identity]

omit [Keys I] in
private theorem apply_edge (a : I.Command v) (r : I.Response a) (b : Nat) (F : Residual I v) :
    (Effect.edge p a r).apply b F = step p b F a r := by
  simp only [Effect.apply, Effect.edge, step, Residual.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · funext z
    apply propext
    apply or_congr_right
    exact ⟨fun ⟨s, past, h, fee, row⟩ => ⟨s, past, h, (p.project ..).2 ⟨fee, row⟩⟩,
      fun ⟨s, past, h, row⟩ => ⟨s, past, h, (p.project ..).1 row⟩⟩
  · apply propext
    rw [withinAfter_iff_rows]
    exact and_congr_right fun _ =>
      ⟨fun all s past h o fee row => all s past h fee ⟨o, row⟩,
        fun all s past h fee ⟨o, row⟩ => all s past h o fee row⟩

omit [Keys I] in
theorem Effect.apply_comp (A : Effect I v u) (B : Effect I u w) (b : Nat) (F : Residual I v) :
    (A.comp B).apply b F = B.apply b (A.apply b F) := by
  simp only [Effect.apply, Effect.comp, Residual.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · funext t k
    apply propext
    constructor
    · rintro ⟨s, j, _, hs, ⟨m, a, c, first, last, rfl⟩, rfl⟩
      exact ⟨m, j + a, c, ⟨s, j, a, hs, first, rfl⟩, last, (Nat.add_assoc ..).symm⟩
    · rintro ⟨m, _, c, ⟨s, j, a, hs, first, rfl⟩, last, rfl⟩
      exact ⟨s, j, a + c, hs, ⟨m, a, c, first, last, rfl⟩, Nat.add_assoc ..⟩
  · funext z
    apply propext
    constructor
    · rintro (prior | ⟨s, j, hs, localHit | ⟨m, a, first, later⟩⟩)
      · exact Or.inl (Or.inl prior)
      · exact Or.inl (Or.inr ⟨s, j, hs, localHit⟩)
      · exact Or.inr ⟨m, j + a, ⟨s, j, a, hs, first, rfl⟩, later⟩
    · rintro ((prior | ⟨s, j, hs, localHit⟩) | ⟨m, _, ⟨s, j, a, hs, first, rfl⟩, later⟩)
      · exact Or.inl prior
      · exact Or.inr ⟨s, j, hs, Or.inl localHit⟩
      · exact Or.inr ⟨s, j, hs, Or.inr ⟨m, a, first, later⟩⟩
  · apply propext
    constructor
    · rintro ⟨prior, h⟩
      refine ⟨⟨prior, fun s j hs a ha => h s j hs a (Or.inl ha)⟩, ?_⟩
      rintro m _ ⟨s, j, a, hs, first, rfl⟩ c last
      exact (Nat.add_assoc j a c).symm ▸ h s j hs (a+c) (Or.inr ⟨m, a, c, first, last, rfl⟩)
    · rintro ⟨⟨prior, first⟩, last⟩
      refine ⟨prior, ?_⟩
      rintro s j hs k (h | ⟨m, a, c, arrive, h, rfl⟩)
      · exact first s j hs k h
      · exact Nat.add_assoc j a c ▸ last m (j+a) ⟨s, j, a, hs, arrive, rfl⟩ c h

omit [Keys I] in
theorem Word.query_holds (W : Word I v u) (b : Nat) (q : Query I u) (F : Residual I v) :
    (W.query q).Holds p b F ↔ q.Holds p b ((W.effect p).apply b F) := by
  induction W with
  | nil => rw [Word.query, Word.effect, apply_identity]
  | edge a r => rw [Word.query, Word.effect, apply_edge, Query.Holds]
  | append A B hA hB =>
    rw [Word.query, Word.effect, Effect.apply_comp, hA, hB]

omit [Keys I] in
theorem Word.query_depth (W : Word I v u) (q : Query I u) :
    (W.query q).depth = W.length + q.depth := by
  induction W with
  | nil => simp [Word.query, Word.length]
  | edge => simp [Word.query, Word.length, Query.depth, Nat.add_comm]
  | append A B hA hB => rw [Word.query, hA, hB, Word.length, Nat.add_assoc]

/-- Active peaks are unsaturated. Exposure and reasons survive an empty posterior. -/
structure Snapshot (I : Interface.{i}) (v : I.View) where
  peaks : I.State v → Option Nat
  seen : I.Terminal → Bool
  exposure : Option Nat

def Snapshot.Correct (X : Snapshot I v) (b : Nat) (F : Residual I v) : Prop :=
  Maxima F.history X.peaks ∧
    (∀ z, X.seen z = true ↔ F.seen z) ∧
    (X.exposure.all (fun k => decide (k ≤ b)) = true ↔ F.priorWithin)

omit [Keys I] in
private theorem peak_bound (T : Table p) {X : Snapshot I v} {H : History I v}
    (h : Maxima H X.peaks) (b : Nat) :
    (T.states v).all (fun s => (X.peaks s).all (fun k => decide (k ≤ b))) = true ↔ Within H b := by
  simp only [List.all_eq_true, Within]
  exact ⟨fun bound s => (bound_maximum (show Maximum (H s) (X.peaks s) from
    ⟨h.1 s, h.2 s⟩) b).1 (bound s (T.allStates s)),
    fun bound s _ => (bound_maximum (show Maximum (H s) (X.peaks s) from
      ⟨h.1 s, h.2 s⟩) b).2 (bound s)⟩

/-- Accumulate pending exposure while preserving the largest earlier spend. -/
def addExposure (T : Table p) (X : Snapshot I v) (exposed : I.State v → Option Nat) :
    Option Nat :=
  (X.exposure.toList ++ ((weightedTotals (T.states v) X.peaks exposed).max?).toList).max?

/-- Accumulate exact reasons from states with a present incoming peak. -/
def addReason (T : Table p) (X : Snapshot I v)
    (reasons : I.State v → List I.Terminal) (z : I.Terminal) : Bool :=
  X.seen z || (T.states v).any (fun s => (X.peaks s).isSome && (reasons s).contains z)

omit [Keys I] in
private theorem addExposure_iff (T : Table p) {X : Snapshot I v} {b : Nat} {F : Residual I v}
    (hX : X.Correct b F) {d : I.State v → Option Nat} {D : I.State v → Nat → Prop}
    (hd : ∀ s, Maximum (D s) (d s)) :
    (addExposure T X d).all (fun k => decide (k ≤ b)) = true ↔
      F.priorWithin ∧ ∀ s past, F.history s past → ∀ fee, D s fee → past + fee ≤ b := by
  have old : Maximum (fun k => X.exposure = some k) X.exposure :=
    ⟨fun _ h => h, fun k h => ⟨k, h, Nat.le_refl _⟩⟩
  have add := maximum_totals (T.states v) T.allStates
    (fun s => show Maximum (F.history s) (X.peaks s) from ⟨hX.1.1 s, hX.1.2 s⟩) hd
  unfold addExposure
  rw [bound_maximum (maximum_or old add)]
  constructor
  · intro all
    refine ⟨hX.2.2.1 ((bound_maximum old b).2 (fun k hk => all k (.inl hk))), ?_⟩
    exact fun s past hs fee hf => all _ (.inr ⟨s, past, fee, hs, hf, rfl⟩)
  · rintro ⟨prior, all⟩ k (h | ⟨s, past, fee, hs, hf, rfl⟩)
    · exact (bound_maximum old b).1 (hX.2.2.2 prior) k h
    · exact all s past hs fee hf

private theorem addReason_iff (T : Table p) {X : Snapshot I v} {b : Nat} {F : Residual I v}
    (hX : X.Correct b F) {R : I.State v → List I.Terminal} {S : I.State v → I.Terminal → Prop}
    (hR : ∀ s z, z ∈ R s ↔ S s z) (z : I.Terminal) :
    addReason T X R z = true ↔ F.seen z ∨ ∃ s past, F.history s past ∧ S s z := by
  simp only [addReason, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    hX.2.1, hR]
  apply or_congr_right
  constructor
  · rintro ⟨s, _, h, hz⟩
    obtain ⟨k, hk⟩ := (support_maximum ⟨hX.1.1 s, hX.1.2 s⟩).1 h
    exact ⟨s, k, hk, hz⟩
  · rintro ⟨s, k, hk, hz⟩
    exact ⟨s, T.allStates s, (support_maximum ⟨hX.1.1 s, hX.1.2 s⟩).2 ⟨k, hk⟩, hz⟩

/-- Compute each output peak once before the lookup escapes. -/
@[macro_inline] def Summary.advance (T : Table p) (A : Summary I v u)
    (x : I.State v → Option Nat) : I.State u → Option Nat :=
  let reached := (T.states v).filterMap fun s => (x s).map (s, ·)
  let peaks := accumulateReturns reached (fun s => (A.cell s).returns)
  fun t => peaks[t]?

theorem Summary.advance_eq (T : Table p) (A : Summary I v u) (x : I.State v → Option Nat) :
    A.advance T x = fun t => (weightedTotals (T.states v) x (fun s => A.returns s t)).max? := by
  funext t
  have listed (s : I.State v) (fee : Nat) :
      (s, fee) ∈ (T.states v).filterMap (fun s => (x s).map (s, ·)) ↔ x s = some fee := by
    simp only [List.mem_filterMap, Option.map_eq_some_iff]
    constructor
    · rintro ⟨m, _, past, reached, same⟩
      cases same
      exact reached
    · intro reached
      exact ⟨s, T.allStates s, fee, reached, rfl⟩
  have sparse : Maximum (fun k => ∃ s a b, x s = some a ∧ A.returns s t = some b ∧ k = a + b)
      (A.advance T x t) := by
    simpa only [Summary.advance, Summary.returns, listed, Cell.returnAt] using
      accumulated_maximum ((T.states v).filterMap fun s => (x s).map (s, ·))
        (fun s => (A.cell s).returns) t
  exact maximum_unique sparse
    (maximum_totals (T.states v) T.allStates
      (fun s => maximum_present (x s)) (fun s => maximum_present (A.returns s t)))

def Summary.apply (T : Table p) (A : Summary I v u) (X : Snapshot I v) : Snapshot I u where
  peaks := A.advance T X.peaks
  seen := addReason T X A.reasons
  exposure := addExposure T X A.exposed

theorem Summary.apply_correct (T : Table p) {A : Summary I v u} {E : Effect I v u}
    {X : Snapshot I v} {b : Nat} {F : Residual I v} (hA : A.Correct E) (hX : X.Correct b F) :
    (A.apply T X).Correct b (E.apply b F) := by
  have ret (t : I.State u) := maximum_totals (T.states v) T.allStates
    (fun s => show Maximum (F.history s) (X.peaks s) from ⟨hX.1.1 s, hX.1.2 s⟩) (fun s => hA.1 s t)
  have retained (t : I.State u) : Maximum ((E.apply b F).history t) ((A.apply T X).peaks t) := by
    simpa only [Summary.apply, Summary.advance_eq, Effect.apply] using ret t
  exact ⟨⟨fun t => (retained t).1, fun t => (retained t).2⟩, addReason_iff T hX hA.2.2,
    addExposure_iff T hX hA.2.1⟩

/-- Current and final-command probes. A final command has no selected reply. -/
inductive Probe (I : Interface.{i}) (v : I.View) where
  | live
  | seen (z : I.Terminal)
  | within
  | sourceAt (a : I.Command v) (z : I.Terminal)
  | withinAfter (a : I.Command v)

def Probe.query : Probe I v → Query I v
  | .live => .live
  | .seen z => .seen z
  | .within => .within
  | .sourceAt a z => .sourceAt a z
  | .withinAfter a => .withinAfter a

def Probe.eval (T : Table p) (X : Snapshot I v) (b : Nat) : Probe I v → Bool
  | .live => (T.states v).any fun s => (X.peaks s).isSome
  | .seen z => X.seen z
  | .within => X.exposure.all (fun k => decide (k ≤ b)) &&
      (T.states v).all (fun s => (X.peaks s).all (fun k => decide (k ≤ b)))
  | .sourceAt a z => addReason T X (commandReasons T a) z
  | .withinAfter a => (addExposure T X (commandExposure T a)).all (fun k => decide (k ≤ b))

theorem Probe.eval_correct (T : Table p) {X : Snapshot I v} {b : Nat} {F : Residual I v}
    (hX : X.Correct b F) (q : Probe I v) : q.eval T X b = true ↔ q.query.Holds p b F := by
  cases q with
  | live =>
    have support s := support_maximum (show Maximum (F.history s) (X.peaks s) from
      ⟨hX.1.1 s, hX.1.2 s⟩)
    simp only [Probe.eval, List.any_eq_true, support, Probe.query, Query.Holds, Live]
    exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, T.allStates s, h⟩⟩
  | seen z => exact hX.2.1 z
  | within =>
    rw [Probe.eval, Bool.and_eq_true]
    exact and_congr hX.2.2 (peak_bound T hX.1 b)
  | sourceAt a z =>
    refine (addReason_iff T hX (commandReasons_correct T a) z).trans (or_congr Iff.rfl ?_)
    exact exists_congr fun s => exists_congr fun _ => and_congr Iff.rfl (p.project ..).symm
  | withinAfter a =>
    refine (addExposure_iff T hX (commandExposure_correct T a)).trans ?_
    exact (and_congr_right fun _ =>
      ⟨fun all s k hs o inc row => all s k hs inc ⟨o, row⟩,
        fun all s k hs inc ⟨o, row⟩ => all s k hs o inc row⟩).trans
        (withinAfter_iff_rows ..).symm

omit [Keys I] in
def Snapshot.root (T : Table p) (peaks : I.State v → Option Nat) : Snapshot I v :=
  ⟨peaks, fun _ => false, ((T.states v).flatMap fun s => (peaks s).toList).max?⟩

/-- Record the current histories in the prior cap guard. -/
def includeInitial (F : Residual I v) (b : Nat) : Residual I v :=
  { F with priorWithin := F.priorWithin ∧ Within F.history b }

omit [Keys I] in
theorem root_correct (T : Table p) {peaks : I.State v → Option Nat} {H : History I v}
    (h : Maxima H peaks) (b : Nat) :
    (Snapshot.root T peaks).Correct b (includeInitial (FixedCapHistory.root H) b) := by
  have peak := maxList ((T.states v).flatMap fun s => (peaks s).toList)
    (P := fun k => ∃ s, peaks s = some k) (by
      intro k
      simp only [List.mem_flatMap, Option.mem_toList]
      exact ⟨fun ⟨s, _, hk⟩ => ⟨s, hk⟩, fun ⟨s, hk⟩ => ⟨s, T.allStates s, hk⟩⟩)
  refine ⟨h, fun _ => ⟨by simp [Snapshot.root], False.elim⟩, (bound_maximum peak b).trans ?_⟩
  constructor
  · intro bound
    refine ⟨True.intro, fun s k hk => ?_⟩
    obtain ⟨j, hj, le⟩ := h.2 s k hk
    exact Nat.le_trans le (bound j ⟨s, hj⟩)
  · rintro ⟨_, bound⟩ k ⟨s, hk⟩
    exact bound s k (h.1 s k hk)

omit [Keys I] in
private theorem includeInitial_rows (b : Nat) (F : Residual I v) (a : I.Command v) :
    WithinAfter p b (includeInitial F b) a ↔ WithinAfter p b F a := by
  rw [withinAfter_iff_rows, withinAfter_iff_rows]
  constructor
  · exact fun ⟨⟨prior, _⟩, all⟩ => ⟨prior, all⟩
  · rintro ⟨prior, all⟩
    refine ⟨⟨prior, fun s k hk => ?_⟩, all⟩
    obtain ⟨o, row⟩ := I.total s a
    obtain ⟨fee, hfee⟩ := (p.project ..).1 row
    exact Nat.le_trans (Nat.le_add_right _ _) (all s k hk o fee hfee)

omit [Keys I] in
theorem includeInitial_query (b : Nat) (F : Residual I v) (q : Query I v) :
    q.Holds p b (includeInitial F b) ↔ q.Holds p b F := by
  cases q with
  | live | seen | sourceAt => rfl
  | within => change (_ ∧ Within F.history b) ↔ _; simp [includeInitial, Query.Holds]
  | withinAfter a => exact includeInitial_rows b F a
  | follow a r tail =>
    have same : step p b (includeInitial F b) a r = step p b F a r := by
      simp only [step, Residual.mk.injEq]
      exact ⟨rfl, rfl, propext (includeInitial_rows b F a)⟩
    rw [Query.Holds, Query.Holds, same]

-- The half power is evaluated once. Squaring consumes its completed cells.
private def binaryPower {A : Type j} (one : A) (mul : A → A → A) (base : A) (n : Nat) : A :=
  Nat.binaryRec' one (fun odd _ _ half =>
    let squared := mul half half
    if odd then mul squared base else squared) n

private theorem binaryPower_rel {A : Type i} {B : Type j} {Rel : A → B → Prop}
    {oneA : A} {oneB : B} {mulA : A → A → A} {mulB : B → B → B} {baseA : A} {baseB : B}
    (zero : Rel oneA oneB)
    (mul : ∀ {a a' b b'}, Rel a b → Rel a' b' → Rel (mulA a a') (mulB b b'))
    (base : Rel baseA baseB) (n : Nat) :
    Rel (binaryPower oneA mulA baseA n) (binaryPower oneB mulB baseB n) := by
  induction n using Nat.binaryRec' with
  | zero => simpa [binaryPower, Nat.binaryRec'_zero] using zero
  | bit odd n valid ih =>
    rw [binaryPower, Nat.binaryRec'_eq odd n valid, binaryPower, Nat.binaryRec'_eq odd n valid]
    cases odd
    · exact mul ih ih
    · exact mul (mul ih ih) base

private theorem binaryPower_depth {A : Type i} (one : A) (mul : A → A → A) (base : A)
    (length : A → Nat) (zero : length one = 0)
    (add : ∀ a b, length (mul a b) = length a + length b) (n : Nat) :
    length (binaryPower one mul base n) = n * length base := by
  induction n using Nat.binaryRec' with
  | zero => simpa [binaryPower, Nat.binaryRec'_zero] using zero
  | bit odd n valid ih =>
    rw [binaryPower, Nat.binaryRec'_eq odd n valid]
    let half := binaryPower one mul base n
    change length (if odd then mul (mul half half) base else mul half half) = _
    have hl : length half = n * length base := ih
    cases odd <;> simp [add, hl, Nat.bit_val, Nat.add_mul, Nat.two_mul]

/-- Only a word returning to the same public view can be repeated. -/
inductive Replay (I : Interface.{i}) : I.View → I.View → Type i where
  | word {v u : I.View} : Word I v u → Replay I v u
  | append {v u w : I.View} : Replay I v u → Replay I u w → Replay I v w
  | power {v : I.View} : Word I v v → Nat → Replay I v v

omit [Keys I] in
def Replay.expand : {v u : I.View} → Replay I v u → Word I v u
  | _, _, .word A => A
  | _, _, .append A B => .append A.expand B.expand
  | _, _, .power A n => binaryPower .nil Word.append A n

omit [Keys I] in
def Replay.length : {v u : I.View} → Replay I v u → Nat
  | _, _, .word A => A.length
  | _, _, .append A B => A.length + B.length
  | _, _, .power A n => n * A.length

def Replay.summarize (T : Table p) : {v u : I.View} → Replay I v u → Summary I v u
  | _, _, .word A => A.summarize T
  | _, _, .append A B => (A.summarize T).comp T (B.summarize T)
  | _, _, .power _ 0 => Summary.identity T
  | _, _, .power A (n + 1) =>
    binaryPower (Summary.identity T) (fun x y => x.comp T y) (A.summarize T) (n + 1)

theorem Replay.summarize_correct (T : Table p) (R : Replay I v u) :
    (R.summarize T).Correct (R.expand.effect p) := by
  induction R with
  | word A => exact A.summarize_correct T
  | append _ _ hA hB => exact Summary.comp_correct T hA hB
  | power A n =>
    cases n with
    | zero => exact Summary.identity_correct T
    | succ n =>
      exact binaryPower_rel (Rel := fun (S : Summary I _ _) (W : Word I _ _) => S.Correct (W.effect p))
        (Summary.identity_correct T) (Summary.comp_correct T) (A.summarize_correct T) (n + 1)

omit [Keys I] in
theorem Replay.expand_length (R : Replay I v u) : R.expand.length = R.length := by
  induction R with
  | word _ => rfl
  | append _ _ hA hB => simp only [Replay.expand, Replay.length, Word.length, hA, hB]
  | power A n => exact binaryPower_depth .nil Word.append A Word.length rfl (fun _ _ => rfl) n

/-- Execute a compressed upper witness at one root without expanding its word. -/
def Replay.check (T : Table p) (R : Replay I v u) (peaks : I.State v → Option Nat)
    (b : Nat) (q : Probe I u) : Bool :=
  q.eval T ((R.summarize T).apply T (Snapshot.root T peaks)) b

theorem Replay.check_correct (T : Table p) (R : Replay I v u)
    {peaks : I.State v → Option Nat} {H : History I v} (h : Maxima H peaks) (b : Nat) (q : Probe I u) :
    R.check T peaks b q = true ↔ (R.expand.query q.query).Holds p b (FixedCapHistory.root H) :=
  (Probe.eval_correct T (Summary.apply_correct T (R.summarize_correct T) (root_correct T h b)) q).trans
    (((R.expand.query_holds b q.query _).symm).trans (includeInitial_query b _ _))

omit [Keys I] in
theorem Replay.check_depth (R : Replay I v u) (q : Probe I u) :
    (R.expand.query q.query).depth = R.length + q.query.depth :=
  (R.expand.query_depth q.query).trans (congrArg (· + q.query.depth) R.expand_length)

/-- The same materialized summary is checked at both roots. A witness is directed
from the root satisfying the probe to the root failing it. -/
def Replay.checkSeparation (T : Table p) (R : Replay I v u)
    (left right : I.State v → Option Nat) (b : Nat) (q : Probe I u) : Bool :=
  let summary := R.summarize T
  let check := fun peaks => q.eval T (summary.apply T (Snapshot.root T peaks)) b
  check left && !check right

local instance replyEquality : {v : I.View} → (a : I.Command v) → DecidableEq (I.Response a) :=
  fun {_} a => Keys.response a

theorem Replay.checkSeparation_correct (T : Table p) (R : Replay I v u)
    {left right : I.State v → Option Nat} {H G : History I v}
    (hH : Maxima H left) (hG : Maxima G right) (b : Nat) (q : Probe I u) :
    let query := R.expand.query q.query
    let client := query.spine.toClient false
    R.checkSeparation T left right b q = true ↔
      Observes p b (FixedCapHistory.root H) client query.channel ∧
      ¬ Observes p b (FixedCapHistory.root G) client query.channel := by
  have notTrue (result : Bool) : (!result) = true ↔ ¬ result = true := by
    cases result <;> decide
  dsimp only
  rw [Replay.checkSeparation, Bool.and_eq_true]
  change R.check T left b q = true ∧ (!R.check T right b q) = true ↔ _
  rw [notTrue, R.check_correct T hH, R.check_correct T hG,
    Query.observes_spine, Query.observes_spine]

end Minerva.Transition.PricedWordSummary

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.identity_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.identity_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.edge_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.edge_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.comp_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.comp_correct

/-- info: 'Minerva.Transition.PricedWordSummary.commandReasons_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.commandReasons_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.advance_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.advance_eq

/-- info: 'Minerva.Transition.PricedWordSummary.Word.summarize_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Word.summarize_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Word.query_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Word.query_holds

/-- info: 'Minerva.Transition.PricedWordSummary.Word.query_depth' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Word.query_depth

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.apply_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.apply_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Probe.eval_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Probe.eval_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Replay.summarize_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Replay.summarize_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Replay.expand_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Replay.expand_length

/-- info: 'Minerva.Transition.PricedWordSummary.Replay.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Replay.check_correct

/-- info: 'Minerva.Transition.PricedWordSummary.Replay.check_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Replay.check_depth

/-- info: 'Minerva.Transition.PricedWordSummary.Replay.checkSeparation_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Replay.checkSeparation_correct

/-- info: 'Minerva.Transition.PricedWordSummary.root_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.root_correct

/-- info: 'Minerva.Transition.PricedWordSummary.includeInitial_query' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.includeInitial_query


/-- info: 'Minerva.Transition.PricedWordSummary.Effect.apply_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Effect.apply_comp

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.edge_exposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.edge_exposed

/-- info: 'Minerva.Transition.PricedWordSummary.Summary.edge_reasons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.Summary.edge_reasons

/-- info: 'Minerva.Transition.PricedWordSummary.mem_indexBy_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.mem_indexBy_iff

/-- info: 'Minerva.Transition.PricedWordSummary.CommandBatch.mem_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.CommandBatch.mem_reply

/-- info: 'Minerva.Transition.PricedWordSummary.CommandBatch.mem_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.CommandBatch.mem_exposed

/-- info: 'Minerva.Transition.PricedWordSummary.CommandBatch.mem_stopped' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PricedWordSummary.CommandBatch.mem_stopped
