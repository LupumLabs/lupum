import Minerva.Order.PosetRecognitionLeast

/-!
# Recognition of poset antimatroids from membership queries

The question. `PosetRecognitionLeast` bounds the queries to the least gate that an algorithm
needs to decide whether a family is closed under intersection; on YES least gates of height at
most two it proves the upper bound `3 n + ⌊(n - 2)² / 4⌋`. The least gate and membership are
both functions of the family. How many membership queries are needed, and do the two oracles
differ? This module proves that every algorithm that decides from membership asks at least
`2 ⌊(n - 1)² / 4⌋` membership queries on some YES least gate of height at most two, for
`n ≥ 6`, and that this exceeds the least-gate upper bound from `n = 13`.

What the module owns:

* the model: `memOracle G` answers whether a set is reachable and ignores the letter, so a
  `Query` against it is a membership algorithm and its cost counts membership calls;
  `DecidesMem q`, `q` decides against the membership oracle of every monotone gate; every
  membership decision tree `MemQuery` is such a `Query`, with the same value and cost
  (`MemQuery.run_toQuery`, `MemQuery.cost_toQuery`); membership is a function of the family
  (`memOracle_congr`, `memOracle_leastOf`), so deciding from membership is deciding on least
  gates (`decidesMem_iff_least`); at a reachable set without the letter one gate query is one
  membership query (`oracle_eq_memOracle_insert`), and one membership query is the conjunction
  of `card S` least-gate queries (`memOracle_eq_true_iff_leastOf`);
* the gates: `excPos f`, the least gate of the exception order of `f : β → τ`, where `y` lies
  below `x` unless `x = f y`; its reachable sets are those of `excGate f`
  (`reachable_excPos_iff`, `memOracle_excPos_eq_excGate`), its membership answer is explicit
  (`memOracle_excPos`), and it is a YES least gate of height at most two (`isLeastGate_excPos`,
  `interClosed_excPos`, `heightLE_excPos`, `yesHeightLE_excPos`); the mutant `excOne f y x`
  adds the one set `excZ y (f y) x` of every letter of `β` but `y` with `f y` and `x`
  (`not_reachable_excZ`, `reachable_excOne_iff`, `memOracle_excOne`) and is not a poset
  antimatroid (`not_interClosed_excOne`); so a deciding algorithm names every added set
  (`exists_asked_excZ_of_decidesMem`);
* the bound: against some `excPos f` a deciding algorithm asks at least
  `card β * min (2 (card τ - 1)) (card τ (card τ - 1) / 2)` membership queries
  (`cost_ge_of_decidesMem_exception`); on `Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)`, an
  alphabet of `n ≥ 6` letters, that is `2 ⌊(n - 1)² / 4⌋` on a YES least gate of height at
  most two (`card_alphabet_mem`, `mem_bound`, `exists_cost_ge_mem`);
* the separation: for `n ≥ 13` on that alphabet, some algorithm that decides from the gate asks
  fewer queries on every YES least gate of height at most two than every algorithm that decides
  from membership asks on one of them (`gap_bound`, `height_two_gap`).

Why the adversary works. For a query set `X` write `Y` for the letters of `β` that `X` misses
and `U` for the letters of `τ` that it holds; `X` is feasible for `f` exactly when `f y = u`
for all `y ∈ Y` and `u ∈ U`. The adversary keeps candidates `C y` for `f y`. When every `f`
within the candidates gives the same answer it gives that answer; otherwise `U` is one letter
`u` that every row of `Y` still allows, and it removes `u` from one row of `Y` with another
candidate and answers `false`. The mutant of `(f, y, x)` differs from `excPos f` only at
`excZ y (f y) x`, so a deciding algorithm names it for every `x ≠ f y`. The potential of a row
with candidates `C` is the least, over nonempty `D ⊆ C`, of `card (C \ D)` plus the number of
pairs of letters of `τ` that meet `D` and are not yet named; a removal or a named pair lowers
the sum by at most one, and before any query it is `card β * min (2 (t - 1)) (t (t - 1) / 2)`.
The proof carries a choice of targets `D y` through the induction instead of the minimum.

Non-claims. No upper bound under membership is proved here: no recognizer from membership is
stated, and the bound is not shown to be the value of the game on the exception orders and their
mutants, nor exact in any other sense. The bound is on exception orders chosen against the
algorithm: the gate depends on the algorithm, and no single hard gate is exhibited. The cost
counts membership calls, repeats included; computation is free; the algorithms are
deterministic and right on every monotone gate. Nothing is stated below `n = 6`: for
`3 ≤ n ≤ 5` the exception orders give less than `2 ⌊(n - 1)² / 4⌋` on every split of the
alphabet (`6` against `8` at `n = 5`), a limit of the method and not a known falsity. The
separation compares worst cases over YES least gates of height at most two on one alphabet of
`n` letters and holds from `n = 13`; at `n = 12` the two bounds are `61` and `60`. Nothing is
stated about the two oracles on other inputs. The simulations between the oracles are stated
query by query, not for algorithms.

Citations. The exception orders, the one-set mutants, the answer rule and the potential follow
the paper argument of the literature review of the recognition question, replicated by an
exhaustive search of the adversary's states and of the game values on small shapes; the
least-gate upper bound is `exists_least_height_two_recognizer`.
-/

namespace Minerva.Order.PosetRecognitionMembership

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion
open Minerva.Order.PosetRecognition Minerva.Order.PosetRecognitionQueries
  Minerva.Order.PosetRecognitionCertificates Minerva.Order.PosetRecognitionAcceptance
  Minerva.Order.PosetRecognitionLeast
open scoped List

/-! ## Membership queries -/

section Model

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **The membership oracle of a gate.** It answers whether the set is reachable, that is,
feasible in the family of the gate, and ignores the letter. A `Query` against it is a membership
algorithm, and its cost is the number of membership calls. -/
def memOracle (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] :
    α → Finset α → Bool :=
  fun _ S => decide (Reachable G.Enabled S)

/-- **Deciding from membership.** Against the membership oracle of every monotone gate, `q`
answers whether the reachable family is closed under intersection. -/
def DecidesMem (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
    q.run (memOracle G) = true ↔ InterClosed (family (monotone_locallyPersistent G))

/-- **Membership is a function of the family.** Gates with the same reachable sets have the
same membership oracle. -/
theorem memOracle_congr {G G' : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)]
    [∀ x s, Decidable (G'.Enabled x s)]
    (h : ∀ S, Reachable G.Enabled S ↔ Reachable G'.Enabled S) : memOracle G = memOracle G' :=
  funext fun _ => funext fun S => decide_eq_decide.mpr (h S)

/-- The membership oracle of a gate is that of its least gate. -/
theorem memOracle_leastOf (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] :
    memOracle (leastOf G) = memOracle G :=
  memOracle_congr (reachable_leastOf_iff G)

/-- **Deciding from membership is deciding on least gates.** Since the membership oracle and the
family are both those of the least gate, an algorithm decides from membership exactly when it
is right on every least gate. -/
theorem decidesMem_iff_least {q : Query α Bool} :
    DecidesMem q ↔ ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], IsLeastGate G →
      (q.run (memOracle G) = true ↔ InterClosed (family (monotone_locallyPersistent G))) := by
  refine ⟨fun hq G _ _ => hq G, fun h G _ => ?_⟩
  have h1 := h (leastOf G) (isLeastGate_leastOf G)
  rw [memOracle_leastOf] at h1
  rw [h1]
  simp only [InterClosed, family_feasible, reachable_leastOf_iff]

/-- **One gate query at a reachable set is one membership query.** At a reachable set `S`
without `x`, the gate enables `x` exactly when `S` with `x` is reachable. -/
theorem oracle_eq_memOracle_insert (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]
    {x : α} {S : Finset α} (hS : Reachable G.Enabled S) (hx : x ∉ S) :
    oracle G x S = memOracle G x (insert x S) :=
  decide_eq_decide.mpr (enabled_iff (monotone_locallyPersistent G) hS hx)

/-- **One membership query is at most `card S` least-gate queries.** A set is reachable exactly
when the least gate enables each of its letters at the set without that letter. -/
theorem memOracle_eq_true_iff_leastOf (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]
    (x : α) (S : Finset α) :
    memOracle G x S = true ↔ ∀ z ∈ S, oracle (leastOf G) z (S.erase z) = true := by
  simp only [memOracle, oracle, decide_eq_true_eq]
  constructor
  · intro hS
    induction hS with
    | empty => exact fun z hz => absurd hz (Finset.notMem_empty z)
    | @insert s a hs ha hen ih =>
      intro z hz
      by_cases hza : z = a
      · subst hza
        rw [Finset.erase_insert ha]
        exact ⟨s, subset_rfl, ha, hs, Reachable.insert hs ha hen⟩
      · obtain ⟨R, hRS, hzR, hR, hzR₂⟩ := ih z ((Finset.mem_insert.mp hz).resolve_left hza)
        exact ⟨R, hRS.trans (Finset.erase_subset_erase z (Finset.subset_insert a s)), hzR, hR,
          hzR₂⟩
  · intro h
    refine (reachable_iff_sat G S).mpr (le_antisymm (fun w hw => ?_) fun z hz => ?_)
    · by_contra hwS
      exact Finset.disjoint_left.mp (sat_disjoint G _) hw
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩)
    · obtain ⟨R, hRS, -, -, hzR₂⟩ := h z hz
      have hsub : insert z R ⊆ S := Finset.insert_subset hz (hRS.trans (Finset.erase_subset z S))
      exact subset_sat G _ hzR₂ (Finset.disjoint_of_subset_left hsub Finset.disjoint_sdiff)
        (Finset.mem_insert_self z R)

end Model

/-! ## Membership decision trees -/

section Trees

variable {α : Type*} {β : Type*}

/-- **A membership decision tree** with answers in `β`: stop with a value, or ask whether a set
is feasible and continue with the answer. -/
inductive MemQuery (α : Type*) (β : Type*)
  /-- Stop with the value `b`. -/
  | done (b : β)
  /-- Ask whether `S` is feasible and continue with the answer. -/
  | ask (S : Finset α) (next : Bool → MemQuery α β)

namespace MemQuery

/-- The value of the tree against a membership oracle. -/
def run (m : Finset α → Bool) : MemQuery α β → β
  | done b => b
  | ask S next => run m (next (m S))

/-- The number of membership calls of the tree against a membership oracle. -/
def cost (m : Finset α → Bool) : MemQuery α β → ℕ
  | done _ => 0
  | ask S next => cost m (next (m S)) + 1

/-- The tree as a `Query` that names the letter `c` at every call. -/
def toQuery (c : α) : MemQuery α β → Query α β
  | done b => .done b
  | ask S next => .ask c S fun a => toQuery c (next a)

/-- The tree and its `Query` have the same value; against `memOracle G`, whose answer ignores
the letter, the value is that of the tree against membership in the family. -/
theorem run_toQuery (o : α → Finset α → Bool) (c : α) :
    ∀ T : MemQuery α β, (T.toQuery c).run o = T.run (o c)
  | done _ => rfl
  | ask S next => run_toQuery o c (next (o c S))

/-- The tree and its `Query` ask the same number of calls. So a lower bound for every
`Query` against `memOracle` is a lower bound for every membership decision tree on a
nonempty alphabet. -/
theorem cost_toQuery (o : α → Finset α → Bool) (c : α) :
    ∀ T : MemQuery α β, (T.toQuery c).cost o = T.cost (o c)
  | done _ => rfl
  | ask S next => by
    rw [toQuery, Query.cost_ask, cost, cost_toQuery o c (next (o c S))]

end MemQuery

end Trees

/-! ## Exception orders and one-set mutants -/

section Exception

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ]

/-- **The exception order as a least gate.** For `f : β → τ` on `β ⊕ τ`, a letter of `β` is
always enabled, and a letter `x` of `τ` is enabled at a set that holds every letter `y` of `β`
with `f y ≠ x`. This is `excGate f` without its threshold clause; its order puts `y` below `x`
exactly when `x` is not the exception `f y` of `y`. -/
def excPos (f : β → τ) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr x, S => ∀ y : β, f y ≠ x → .inl y ∈ S
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr _, _, _, hst, h => fun y hy => hst (h y hy)

/-- **The one-set mutant.** The gate `excPos f`, where `x` is also enabled at a set that holds
every letter of `β` except `y`, and the exception `f y` of `y`. -/
def excOne (f : β → τ) (y : β) (x : τ) : MonotoneGate (β ⊕ τ) where
  Enabled v S := (excPos f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)
  mono := fun v _ _ hst h => h.imp ((excPos f).mono v _ _ hst)
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun y' hy' => hst (h2 y' hy'), hst h3⟩

variable [Fintype β] [Fintype τ]

/-- **The added set of a mutant**: every letter of `β` but `y`, with the letters `u` and `x` of
`τ`. -/
def excZ (y : β) (u x : τ) : Finset (β ⊕ τ) :=
  insert (.inr x) (insert (.inr u) ((Finset.univ.erase y).image Sum.inl))

omit [Fintype τ] in
/-- A letter of `β` lies in the added set exactly when it is not `y`. -/
private theorem inl_mem_excZ {y b : β} {u x : τ} :
    (.inl b : β ⊕ τ) ∈ excZ y u x ↔ b ≠ y := by
  simp [excZ]

omit [Fintype τ] in
/-- A letter of `τ` lies in the added set exactly when it is `x` or `u`. -/
private theorem inr_mem_excZ {y : β} {u x v : τ} :
    (.inr v : β ⊕ τ) ∈ excZ y u x ↔ v = x ∨ v = u := by
  simp [excZ]

/-- The exception order is decidable. -/
instance excPos_decidable (f : β → τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((excPos f).Enabled v S)
  | .inl _, _ => isTrue trivial
  | .inr x, S => inferInstanceAs (Decidable (∀ y : β, f y ≠ x → .inl y ∈ S))

/-- The mutant is decidable. -/
instance excOne_decidable (f : β → τ) (y : β) (x : τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((excOne f y x).Enabled v S) := fun v S =>
  inferInstanceAs (Decidable ((excPos f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)))

omit [Fintype β] [Fintype τ] in
/-- **The family of the exception order.** A set is reachable exactly when each letter `x` of
`τ` in it comes with every letter `y` of `β` whose exception is not `x`: the down-sets of the
order. -/
theorem reachable_excPos_iff (f : β → τ) (S : Finset (β ⊕ τ)) :
    Reachable (excPos f).Enabled S ↔ ∀ x : τ, .inr x ∈ S → ∀ y : β, f y ≠ x → .inl y ∈ S := by
  constructor
  · intro h
    induction h with
    | empty => exact fun x hx => absurd hx (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro x hx y hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_insert_of_mem (hen y hy)
      · exact Finset.mem_insert_of_mem (ih x hx y hy)
  · intro h
    have h1 : Reachable (excPos f).Enabled (∅ ∪ S.filter fun z => z.isLeft) :=
      reachable_union_enabled (excPos f) Reachable.empty _ fun z hz => by
        obtain ⟨-, hl⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => trivial
        | inr y => simp at hl
    have h2 := reachable_union_enabled (excPos f) h1 (S.filter fun z => z.isRight)
      fun z hz => by
        obtain ⟨hzS, hr⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => simp at hr
        | inr x =>
          intro y hy
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h x hzS y hy, rfl⟩)
    have hS : (∅ ∪ S.filter fun z => z.isLeft) ∪ (S.filter fun z => z.isRight) = S := by
      ext z
      cases z <;> simp
    rwa [hS] at h2

/-- **The same family as the exception gate.** `excPos f` and `excGate f` have the same
membership oracle. -/
theorem memOracle_excPos_eq_excGate (f : β → τ) :
    memOracle (excPos f) = memOracle (excGate f) :=
  memOracle_congr fun S => (reachable_excPos_iff f S).trans (reachable_excGate_iff f S).symm

/-- **The membership answer of the exception order.** A set is feasible exactly when every
letter `x` of `τ` in it is the exception of every letter of `β` that the set misses. -/
theorem memOracle_excPos (f : β → τ) (v : β ⊕ τ) (S : Finset (β ⊕ τ)) :
    memOracle (excPos f) v S = decide (∀ x : τ, .inr x ∈ S → ∀ y : β, .inl y ∉ S → f y = x) := by
  refine decide_eq_decide.mpr ((reachable_excPos_iff f S).trans ?_)
  refine forall_congr' fun x => imp_congr_right fun _ => forall_congr' fun y => ?_
  exact ⟨fun h hy => by_contra fun hne => hy (h hne), fun h hne => by_contra fun hy => hne (h hy)⟩

omit [Fintype β] [Fintype τ] in
/-- The exception order is a poset antimatroid. -/
theorem interClosed_excPos (f : β → τ) :
    InterClosed (family (monotone_locallyPersistent (excPos f))) := by
  intro A B hA hB
  have hA : Reachable (excPos f).Enabled A := hA
  have hB : Reachable (excPos f).Enabled B := hB
  show Reachable (excPos f).Enabled (A ∩ B)
  rw [reachable_excPos_iff] at hA hB ⊢
  intro x hx y hy
  rw [Finset.mem_inter] at hx ⊢
  exact ⟨hA x hx.1 y hy, hB x hx.2 y hy⟩

omit [Fintype τ] in
/-- **The exception order is a least gate**: it enables a letter only where its family forces
it. -/
theorem isLeastGate_excPos (f : β → τ) : IsLeastGate (excPos f) := by
  rintro (b | x) S h
  · exact ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, Reachable.empty,
      Reachable.insert Reachable.empty (Finset.notMem_empty _) trivial⟩
  · have hxR : (.inr x : β ⊕ τ) ∉ (Finset.univ.filter fun y => f y ≠ x).image Sum.inl := by
      simp
    have hR : Reachable (excPos f).Enabled
        ((Finset.univ.filter fun y => f y ≠ x).image Sum.inl) :=
      (reachable_excPos_iff f _).mpr fun u hu => by simp at hu
    refine ⟨(Finset.univ.filter fun y => f y ≠ x).image Sum.inl, fun z hz => ?_, hxR, hR,
      Reachable.insert hR hxR fun y hy => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact h y (Finset.mem_filter.mp hy).2
    · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)

/-- In the exception order a letter of `β` strictly needs nothing: the set of that letter
alone is reachable. -/
private theorem not_strictNeeds_excPos_inl (f : β → τ) (e : β ⊕ τ) (y : β) :
    ¬strictNeeds (excPos f) e (.inl y) := by
  rintro ⟨hne, he⟩
  have hr : Reachable (excPos f).Enabled {.inl y} :=
    (reachable_excPos_iff f _).mpr fun x hx => absurd hx (by simp)
  exact hne (Finset.mem_singleton.mp
    ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_singleton_self _)))

/-- In the exception order a strict predecessor is a letter of `β`: a letter of `τ` is
reachable together with all the letters of `β` alone. -/
private theorem exists_inl_of_strictNeeds_excPos (f : β → τ) {e d : β ⊕ τ}
    (h : strictNeeds (excPos f) e d) : ∃ y, e = .inl y := by
  cases d with
  | inl y => exact absurd h (not_strictNeeds_excPos_inl f e y)
  | inr x =>
    obtain ⟨hne, he⟩ := h
    have hr : Reachable (excPos f).Enabled (insert (.inr x) (Finset.univ.image Sum.inl)) :=
      (reachable_excPos_iff f _).mpr fun _ _ y _ =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    rcases Finset.mem_insert.mp ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_insert_self _ _))
      with h | h
    · exact absurd h hne
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨y, rfl⟩

/-- The order of the exception gate has height at most two: a letter of `β` strictly needs
nothing, and a letter of `τ` strictly needs letters of `β` only. -/
theorem heightLE_excPos (f : β → τ) : HeightLE (excPos f) 2 := by
  rintro ⟨c, -, hc⟩
  obtain ⟨y, hy⟩ := exists_inl_of_strictNeeds_excPos f (hc 1 2 (by decide))
  exact not_strictNeeds_excPos_inl f (c 0) y (hy ▸ hc 0 1 (by decide))

/-- Every exception order is a YES gate of height at most two. -/
theorem yesHeightLE_excPos (f : β → τ) : YesHeightLE (excPos f) 2 :=
  ⟨interClosed_excPos f, heightLE_excPos f⟩

omit [Fintype τ] in
/-- **The added set is new.** For `x ≠ f y` the set `excZ y (f y) x` is not reachable in the
exception order: it holds `x` and misses `y`, which lies below `x`. -/
theorem not_reachable_excZ (f : β → τ) {y : β} {x : τ} (hx : f y ≠ x) :
    ¬Reachable (excPos f).Enabled (excZ y (f y) x) := by
  intro h
  exact inl_mem_excZ.mp ((reachable_excPos_iff f _).mp h x (inr_mem_excZ.mpr (.inl rfl)) y hx) rfl

omit [Fintype τ] in
/-- **The family of the mutant**: the reachable sets of the exception order and the one set
`excZ y (f y) x`. -/
theorem reachable_excOne_iff (f : β → τ) (y : β) (x : τ) (S : Finset (β ⊕ τ)) :
    Reachable (excOne f y x).Enabled S ↔
      Reachable (excPos f).Enabled S ∨ S = excZ y (f y) x := by
  constructor
  · intro h
    induction h with
    | empty => exact .inl Reachable.empty
    | @insert s z hs hz hen ih =>
      rcases ih with hP | rfl
      · rcases hen with hen | ⟨rfl, hall, hfy⟩
        · exact .inl (Reachable.insert hP hz hen)
        · by_cases hy : (.inl y : β ⊕ τ) ∈ s
          · refine .inl (Reachable.insert hP hz fun y' _ => ?_)
            by_cases h' : y' = y
            · exact h' ▸ hy
            · exact hall y' h'
          · refine .inr (Finset.ext fun w => ?_)
            rw [Finset.mem_insert]
            rcases w with b | v
            · rw [inl_mem_excZ]
              refine ⟨fun h => ?_, fun h => .inr (hall b h)⟩
              rcases h with h | h
              · exact absurd h (by simp)
              · rintro rfl
                exact hy h
            · rw [inr_mem_excZ]
              refine ⟨fun h => ?_, fun h => ?_⟩
              · rcases h with h | h
                · exact .inl (Sum.inr.inj h)
                · exact .inr (by_contra fun hne =>
                    hy ((reachable_excPos_iff f s).mp hP v h y fun h => hne h.symm))
              · rcases h with rfl | rfl
                · exact .inl rfl
                · exact .inr hfy
      · rcases hen with hen | ⟨rfl, -, -⟩
        · rcases z with b | v
          · have hb : b = y := by_contra fun h => hz (inl_mem_excZ.mpr h)
            subst hb
            refine .inl ((reachable_excPos_iff f _).mpr fun u _ y' _ => ?_)
            by_cases h' : y' = b
            · exact h' ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (inl_mem_excZ.mpr h')
          · exfalso
            have hv : v ≠ x ∧ v ≠ f y := not_or.mp fun h => hz (inr_mem_excZ.mpr h)
            exact inl_mem_excZ.mp (hen y (Ne.symm hv.2)) rfl
        · exact absurd (inr_mem_excZ.mpr (.inl rfl)) hz
  · rintro (h | rfl)
    · exact reachable_of_imp (fun _ _ h => .inl h) h
    · have hA : Reachable (excPos f).Enabled
          (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl)) := by
        refine (reachable_excPos_iff f _).mpr fun u hu y' hy' => ?_
        have hu : u = f y := by simpa using hu
        subst hu
        refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_)
        exact Finset.mem_erase.mpr ⟨fun h => hy' (h ▸ rfl), Finset.mem_univ _⟩
      have hA1 : Reachable (excOne f y x).Enabled
          (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl)) :=
        reachable_of_imp (fun _ _ h => .inl h) hA
      unfold excZ
      by_cases hx : x = f y
      · subst hx
        rwa [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      · refine Reachable.insert hA1 (by simp [hx]) (.inr ⟨rfl, fun y' hy' => ?_,
          Finset.mem_insert_self _ _⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨hy', Finset.mem_univ _⟩))

/-- **The mutant differs at one set.** Its membership answer is that of the exception order,
except `true` at `excZ y (f y) x`. -/
theorem memOracle_excOne (f : β → τ) (y : β) (x : τ) (v : β ⊕ τ) (S : Finset (β ⊕ τ)) :
    memOracle (excOne f y x) v S = (decide (S = excZ y (f y) x) || memOracle (excPos f) v S) := by
  rw [Bool.or_comm]
  exact (decide_eq_decide.mpr (reachable_excOne_iff f y x S)).trans (Bool.decide_or _ _)

omit [Fintype τ] in
/-- **The mutant is not a poset antimatroid**: the added set meets the reachable set of all of
`β` with `x` in a set that holds `x` and misses `y`. -/
theorem not_interClosed_excOne (f : β → τ) {y : β} {x : τ} (hx : f y ≠ x) :
    ¬InterClosed (family (monotone_locallyPersistent (excOne f y x))) := by
  intro hi
  have hA : Reachable (excOne f y x).Enabled (excZ y (f y) x) :=
    (reachable_excOne_iff f y x _).mpr (.inr rfl)
  have hB : Reachable (excOne f y x).Enabled (insert (.inr x) (Finset.univ.image Sum.inl)) :=
    (reachable_excOne_iff f y x _).mpr (.inl ((reachable_excPos_iff f _).mpr fun _ _ y' _ =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y'))))
  have hAB : Reachable (excOne f y x).Enabled
      (excZ y (f y) x ∩ insert (.inr x) (Finset.univ.image Sum.inl)) := hi _ _ hA hB
  have hxAB : (.inr x : β ⊕ τ) ∈ excZ y (f y) x ∩ insert (.inr x) (Finset.univ.image Sum.inl) :=
    Finset.mem_inter.mpr ⟨inr_mem_excZ.mpr (.inl rfl), Finset.mem_insert_self _ _⟩
  rcases (reachable_excOne_iff f y x _).mp hAB with hP | hZ
  · exact inl_mem_excZ.mp
      (Finset.mem_inter.mp ((reachable_excPos_iff f _).mp hP x hxAB y hx)).1 rfl
  · have h : (.inr (f y) : β ⊕ τ) ∈
        excZ y (f y) x ∩ insert (.inr x) (Finset.univ.image Sum.inl) := by
      rw [hZ]
      exact inr_mem_excZ.mpr (.inr rfl)
    have h2 := (Finset.mem_inter.mp h).2
    simp only [Finset.mem_insert, Sum.inr.injEq, Finset.mem_image, reduceCtorEq, and_false,
      exists_false, or_false] at h2
    exact hx h2

/-- **A deciding algorithm names every added set.** Against the exception order of `f`, an
algorithm that decides from membership asks at `excZ y (f y) x` for every `y` and `x ≠ f y`;
otherwise the mutant gets the same answers and the same verdict. -/
theorem exists_asked_excZ_of_decidesMem {q : Query (β ⊕ τ) Bool} (hq : DecidesMem q)
    (f : β → τ) {y : β} {x : τ} (hx : f y ≠ x) :
    ∃ r ∈ q.asked (memOracle (excPos f)), r.2 = excZ y (f y) x := by
  by_contra hno
  have hagree : ∀ p ∈ q.asked (memOracle (excPos f)),
      memOracle (excOne f y x) p.1 p.2 = memOracle (excPos f) p.1 p.2 := fun p hp => by
    rw [memOracle_excOne, decide_eq_false fun h => hno ⟨p, hp, h⟩, Bool.false_or]
  have hyes : q.run (memOracle (excPos f)) = true := (hq (excPos f)).mpr (interClosed_excPos f)
  rw [← (Query.asked_congr q hagree).2] at hyes
  exact not_interClosed_excOne f hx ((hq (excOne f y x)).mp hyes)

/-! ### The adversary

For a query set `X`, the letters of `β` that `X` misses and the letters of `τ` that it holds
decide its answer. The adversary keeps candidates `C y` for `f y`. The objective of a stage at
targets `D y ⊆ C y` counts the candidates outside the targets and the pairs of letters of `τ`
that meet a target and whose pair set is not yet asked. -/

/-- The pair set of `y` and `p`: every letter of `β` but `y`, and the letters of `p`. -/
private def pairSet (y : β) (p : Finset τ) : Finset (β ⊕ τ) :=
  (Finset.univ.erase y).image Sum.inl ∪ p.image Sum.inr

/-- The list names the pair `p` for `y`: it asks at the pair set. -/
private def Named (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (p : Finset τ) : Prop :=
  ∃ r ∈ l, r.2 = pairSet y p

/-- Naming is decidable. -/
private instance named_decidable (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (p : Finset τ) :
    Decidable (Named l y p) :=
  inferInstanceAs (Decidable (∃ r ∈ l, r.2 = pairSet y p))

/-- The open pairs of `y` at `D`: the two-element sets of letters of `τ` that meet `D` and
that the list has not named for `y`. -/
private def openPairs (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (D : Finset τ) :
    Finset (Finset τ) :=
  (Finset.univ.powersetCard 2).filter fun p => ¬Disjoint p D ∧ ¬Named l y p

/-- The objective of a stage with candidates `C` at the targets `D`: for each letter `y` of
`β`, the candidates outside `D y` and the open pairs of `y` at `D y`. -/
private def memObj (C D : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) : ℕ :=
  ∑ y, ((C y \ D y).card + (openPairs l y (D y)).card)

omit [Fintype τ] in
/-- A letter of `β` lies in a pair set of `y` exactly when it is not `y`. -/
private theorem inl_mem_pairSet {y b : β} {p : Finset τ} :
    (.inl b : β ⊕ τ) ∈ pairSet y p ↔ b ≠ y := by
  simp [pairSet]

omit [Fintype τ] in
/-- A letter of `τ` lies in the pair set of `p` exactly when it lies in `p`. -/
private theorem inr_mem_pairSet {y : β} {p : Finset τ} {v : τ} :
    (.inr v : β ⊕ τ) ∈ pairSet y p ↔ v ∈ p := by
  simp [pairSet]

omit [Fintype τ] in
/-- The added set of a mutant is the pair set of `{u, x}`. -/
private theorem excZ_eq_pairSet (y : β) (u x : τ) : excZ y u x = pairSet y {u, x} := by
  ext w
  rcases w with b | v
  · rw [inl_mem_excZ, inl_mem_pairSet]
  · rw [inr_mem_excZ, inr_mem_pairSet, Finset.mem_insert, Finset.mem_singleton, or_comm]

omit [Fintype τ] in
/-- A pair set determines its letter and its pair. -/
private theorem pairSet_inj {y y' : β} {p p' : Finset τ} (h : pairSet y p = pairSet y' p') :
    y = y' ∧ p = p' := by
  have hy : y = y' := by
    by_contra hne
    have h1 : (.inl y : β ⊕ τ) ∈ pairSet y' p' := inl_mem_pairSet.mpr hne
    rw [← h] at h1
    exact inl_mem_pairSet.mp h1 rfl
  refine ⟨hy, Finset.ext fun v => ?_⟩
  rw [← inr_mem_pairSet (y := y), h, inr_mem_pairSet]

omit [Fintype τ] in
/-- One more query names a pair when the list does or the query asks at its pair set. -/
private theorem named_append_iff {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y : β} {p : Finset τ} :
    Named (l ++ [r]) y p ↔ Named l y p ∨ r.2 = pairSet y p := by
  simp only [Named, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨r', hr' | rfl, h⟩
    · exact .inl ⟨r', hr', h⟩
    · exact .inr h
  · rintro (⟨r', hr', h⟩ | h)
    · exact ⟨r', .inl hr', h⟩
    · exact ⟨r, .inr rfl, h⟩

/-- A query at no pair set leaves the objective unchanged. -/
private theorem memObj_record_of_not (C D : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (h : ∀ y p, p.card = 2 → r.2 ≠ pairSet y p) :
    memObj C D (l ++ [r]) = memObj C D l := by
  have hrow : ∀ y E, openPairs (l ++ [r]) y E = openPairs l y E := by
    intro y E
    refine Finset.filter_congr fun p hp => ?_
    rw [named_append_iff]
    simp only [h y p (Finset.mem_powersetCard.mp hp).2, or_false]
  simp only [memObj, hrow]

/-- **A query names at most one pair.** The objective drops by at most one. -/
private theorem memObj_record (C D : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    (r : (β ⊕ τ) × Finset (β ⊕ τ)) : memObj C D l ≤ memObj C D (l ++ [r]) + 1 := by
  by_cases hr : ∃ y0 p0, p0.card = 2 ∧ r.2 = pairSet y0 p0
  · obtain ⟨y0, p0, -, h0⟩ := hr
    have hkeep : ∀ y E p, p ∈ openPairs l y E → p ∉ openPairs (l ++ [r]) y E →
        y = y0 ∧ p = p0 := by
      intro y E p hp hp'
      simp only [openPairs, Finset.mem_filter] at hp hp'
      by_contra hne
      refine hp' ⟨hp.1, hp.2.1, fun hn => ?_⟩
      rcases named_append_iff.mp hn with hn | hn
      · exact hp.2.2 hn
      · obtain ⟨h1, h2⟩ := pairSet_inj (h0.symm.trans hn)
        exact hne ⟨h1.symm, h2.symm⟩
    have h1 : (openPairs l y0 (D y0)).card ≤ (openPairs (l ++ [r]) y0 (D y0)).card + 1 := by
      refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_insert_le p0 _)
      by_cases hp' : p ∈ openPairs (l ++ [r]) y0 (D y0)
      · exact Finset.mem_insert_of_mem hp'
      · rw [(hkeep y0 _ p hp hp').2]
        exact Finset.mem_insert_self _ _
    have h2 : ∑ y ∈ Finset.univ.erase y0, ((C y \ D y).card + (openPairs l y (D y)).card) ≤
        ∑ y ∈ Finset.univ.erase y0, ((C y \ D y).card + (openPairs (l ++ [r]) y (D y)).card) :=
      Finset.sum_le_sum fun y hy => Nat.add_le_add_left (Finset.card_le_card fun p hp => by
        by_contra hp'
        exact Finset.ne_of_mem_erase hy (hkeep y _ p hp hp').1) _
    unfold memObj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
    omega
  · push Not at hr
    rw [memObj_record_of_not C D l hr]
    exact Nat.le_succ _

/-- **Removing a candidate outside the target lowers the objective by exactly one.** -/
private theorem memObj_erase {C D : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {y0 : β} {u : τ} (hu : u ∈ C y0) (hD : u ∉ D y0) :
    memObj C D l = memObj (Function.update C y0 ((C y0).erase u)) D l + 1 := by
  unfold memObj
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
  have hrest : ∑ y ∈ Finset.univ.erase y0,
      ((Function.update C y0 ((C y0).erase u) y \ D y).card + (openPairs l y (D y)).card) =
      ∑ y ∈ Finset.univ.erase y0, ((C y \ D y).card + (openPairs l y (D y)).card) :=
    Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [hrest, Function.update_self]
  have h1 : ((C y0).erase u \ D y0).card + 1 = (C y0 \ D y0).card := by
    rw [Finset.erase_sdiff_comm, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hu, hD⟩)]
  omega

/-- **The end of the game.** When every pair that meets the candidates is named, the
objective at the candidates themselves is zero. -/
private theorem memObj_self_eq_zero {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (h : ∀ y p, p.card = 2 → ¬Disjoint p (C y) → Named l y p) : memObj C C l = 0 := by
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [Finset.sdiff_self, Finset.card_empty, zero_add, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun p hp hq =>
    hq.2 (h y p (Finset.mem_powersetCard.mp hp).2 hq.1)

/-- The pairs of a sum: `C(a + b, 2) = C(a, 2) + a b + C(b, 2)`. -/
private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ', ih, Nat.choose_one_right, Nat.choose_succ_succ',
      Nat.choose_one_right]
    ring

/-- The arithmetic of a row before any query: with `1 ≤ r ≤ t`,
`(t - r) + (C(t, 2) - C(t - r, 2))` is at least `min (2 (t - 1)) (t (t - 1) / 2)`. -/
private theorem row_init_ge {t r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) :
    min (2 * (t - 1)) (t * (t - 1) / 2) ≤ (t - r) + (t.choose 2 - (t - r).choose 2) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrt
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Nat.add_zero, Nat.choose_zero_succ, Nat.sub_zero, Nat.zero_add, ← Nat.choose_two_right]
    exact min_le_right _ _
  · refine (min_le_left _ _).trans ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : (1 + a).choose 2 = a.choose 2 + a := by
      rw [choose_two_add, show Nat.choose 1 2 = 0 from rfl]
      omega
    have h2 : (1 + a) * (1 + c) = a * c + a + c + 1 := by ring
    rw [choose_two_add, h1, h2]
    omega

omit [DecidableEq β] [Fintype β] in
/-- The pairs that meet a set `D` of `r` letters number `C(t, 2) - C(t - r, 2)`. -/
private theorem card_meeting_pairs (D : Finset τ) :
    ((Finset.univ.powersetCard 2).filter fun p : Finset τ => ¬Disjoint p D).card =
      (Fintype.card τ).choose 2 - (Fintype.card τ - D.card).choose 2 := by
  have hdis : (Finset.univ.powersetCard 2).filter (fun p : Finset τ => Disjoint p D) =
      (Finset.univ \ D).powersetCard 2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ.powersetCard 2)
    (fun p : Finset τ => Disjoint p D)
  rw [hdis, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    Finset.card_univ_sdiff] at hsum
  omega

/-- **The initial objective.** Before any query, with all candidates, every choice of
nonempty targets gives at least the bound. -/
private theorem memObj_init_ge (D : β → Finset τ) (hD : ∀ y, (D y).Nonempty) :
    Fintype.card β * min (2 * (Fintype.card τ - 1))
        (Fintype.card τ * (Fintype.card τ - 1) / 2) ≤
      memObj (fun _ => Finset.univ) D [] := by
  calc Fintype.card β * min (2 * (Fintype.card τ - 1))
        (Fintype.card τ * (Fintype.card τ - 1) / 2) =
      ∑ _y : β, min (2 * (Fintype.card τ - 1)) (Fintype.card τ * (Fintype.card τ - 1) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ memObj (fun _ => Finset.univ) D [] := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hopen : openPairs [] y (D y) =
          (Finset.univ.powersetCard 2).filter fun p => ¬Disjoint p (D y) :=
        Finset.filter_congr fun p _ => by simp [Named]
      rw [hopen, card_meeting_pairs, Finset.card_univ_sdiff]
      exact row_init_ge (Finset.card_pos.mpr (hD y)) (Finset.card_le_univ _)

/-- The adversary answers the query `r` at a stage: an answer `b` and smaller nonempty
candidates such that every `f` within them answers `b`, while the objective at every choice of
targets within them drops by at most one. -/
private def MemAnswers (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    (r : (β ⊕ τ) × Finset (β ⊕ τ)) : Prop :=
  ∃ (b : Bool) (C' : β → Finset τ), (∀ y, C' y ⊆ C y) ∧ (∀ y, (C' y).Nonempty) ∧
    (∀ f : β → τ, (∀ y, f y ∈ C' y) → memOracle (excPos f) r.1 r.2 = b) ∧
    ∀ D : β → Finset τ, (∀ y, D y ⊆ C' y) → memObj C D l ≤ memObj C' D (l ++ [r]) + 1

/-- **The answer rule.** At every stage the adversary answers every query: with the common
answer when all `f` within the candidates agree, and otherwise with `false` after removing the
one top of the set from one missing row that has another candidate. -/
private theorem exists_memAnswers {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (hC : ∀ y, (C y).Nonempty) (r : (β ⊕ τ) × Finset (β ⊕ τ)) : MemAnswers C l r := by
  by_cases hconst : ∃ b, ∀ f : β → τ, (∀ y, f y ∈ C y) → memOracle (excPos f) r.1 r.2 = b
  · obtain ⟨b, hb⟩ := hconst
    exact ⟨b, C, fun _ => subset_rfl, hC, hb, fun D _ => memObj_record C D l r⟩
  · push Not at hconst
    obtain ⟨ft, hft, htrue⟩ := hconst false
    obtain ⟨ff, hff, hfalse⟩ := hconst true
    simp only [memOracle_excPos, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at htrue
    simp only [memOracle_excPos, ne_eq, decide_eq_true_eq] at hfalse
    push Not at hfalse
    obtain ⟨u, hu, y0, hy0, hne⟩ := hfalse
    have htop : ∀ x, (.inr x : β ⊕ τ) ∈ r.2 → x = u := fun x hx =>
      (htrue x hx y0 hy0).symm.trans (htrue u hu y0 hy0)
    have huC : u ∈ C y0 := htrue u hu y0 hy0 ▸ hft y0
    refine ⟨false, Function.update C y0 ((C y0).erase u), fun y => ?_, fun y => ?_,
      fun f hf => ?_, fun D hD => ?_⟩
    · by_cases h : y = y0
      · subst h
        rw [Function.update_self]
        exact Finset.erase_subset _ _
      · rw [Function.update_of_ne h]
    · by_cases h : y = y0
      · subst h
        rw [Function.update_self]
        exact ⟨ff y, Finset.mem_erase.mpr ⟨hne, hff y⟩⟩
      · rw [Function.update_of_ne h]
        exact hC y
    · have h0 := hf y0
      rw [Function.update_self] at h0
      rw [memOracle_excPos, decide_eq_false_iff_not]
      exact fun h => (Finset.mem_erase.mp h0).1 (h u hu y0 hy0)
    · have hnot : ∀ y p, p.card = 2 → r.2 ≠ pairSet y p := by
        intro y p hp heq
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp
        have ha : (.inr a : β ⊕ τ) ∈ r.2 := heq ▸ inr_mem_pairSet.mpr (by simp)
        have hb : (.inr b : β ⊕ τ) ∈ r.2 := heq ▸ inr_mem_pairSet.mpr (by simp)
        exact hab ((htop a ha).trans (htop b hb).symm)
      have hD0 := hD y0
      rw [Function.update_self] at hD0
      rw [memObj_record_of_not _ D l hnot,
        memObj_erase huC fun h => (Finset.mem_erase.mp (hD0 h)).1 rfl]

/-- **The adversary bound.** From a stage, against the exception order of some `f` within
the candidates, either the algorithm misses an added set or the objective of the stage at some
nonempty targets within the candidates is at most its cost. -/
private theorem mem_adversary (q : Query (β ⊕ τ) Bool) :
    ∀ (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))), (∀ y, (C y).Nonempty) →
      ∃ f : β → τ, (∀ y, f y ∈ C y) ∧
        ((∀ y x, f y ≠ x → ∃ r ∈ l ++ q.asked (memOracle (excPos f)), r.2 = excZ y (f y) x) →
          ∃ D : β → Finset τ, (∀ y, D y ⊆ C y ∧ (D y).Nonempty) ∧
            memObj C D l ≤ q.cost (memOracle (excPos f))) := by
  induction q with
  | done b =>
    intro C l hC
    choose g hg using hC
    by_cases hopen : ∃ y0 p, p.card = 2 ∧ ¬Disjoint p (C y0) ∧ ¬Named l y0 p
    · obtain ⟨y0, p, hp2, hmeet, hnn⟩ := hopen
      obtain ⟨w, hwp, hwC⟩ := Finset.not_disjoint_iff.mp hmeet
      obtain ⟨x, hxw, hpx⟩ : ∃ x, x ≠ w ∧ p = {w, x} := by
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
        rcases Finset.mem_insert.mp hwp with rfl | hw
        · exact ⟨b, hab.symm, rfl⟩
        · rw [Finset.mem_singleton] at hw
          subst hw
          exact ⟨a, hab, Finset.pair_comm _ _⟩
      refine ⟨Function.update g y0 w, fun y => ?_, fun hhit => ?_⟩
      · by_cases h : y = y0
        · subst h
          rw [Function.update_self]
          exact hwC
        · rw [Function.update_of_ne h]
          exact hg y
      · exfalso
        obtain ⟨r, hr, hr2⟩ := hhit y0 x (by rw [Function.update_self]; exact hxw.symm)
        rw [Function.update_self, excZ_eq_pairSet, ← hpx] at hr2
        simp only [Query.asked, List.append_nil] at hr
        exact hnn ⟨r, hr, hr2⟩
    · push Not at hopen
      refine ⟨g, hg, fun _ => ⟨C, fun y => ⟨subset_rfl, g y, hg y⟩, ?_⟩⟩
      rw [memObj_self_eq_zero hopen]
      exact Nat.zero_le _
  | ask w S next ih =>
    intro C l hC
    obtain ⟨b, C', hsub, hne, horacle, hpot⟩ := exists_memAnswers (l := l) hC (w, S)
    obtain ⟨f, hf, himp⟩ := ih b C' (l ++ [(w, S)]) hne
    refine ⟨f, fun y => hsub y (hf y), fun hhit => ?_⟩
    have hb : memOracle (excPos f) w S = b := horacle f hf
    have hasked : (Query.ask w S next).asked (memOracle (excPos f)) =
        (w, S) :: (next b).asked (memOracle (excPos f)) := by
      simp only [Query.asked, hb]
    obtain ⟨D, hD, hc⟩ := himp fun y x hx => by
      have h1 := hhit y x hx
      rwa [hasked, ← List.singleton_append, ← List.append_assoc] at h1
    refine ⟨D, fun y => ⟨(hD y).1.trans (hsub y), (hD y).2⟩, ?_⟩
    have hp := hpot D fun y => (hD y).1
    rw [Query.cost_ask, hb]
    omega

/-- **The membership bound on exception orders.** An algorithm that decides from membership
asks, against the exception order of some `f`, at least
`card β * min (2 (card τ - 1)) (card τ (card τ - 1) / 2)` membership queries. -/
theorem cost_ge_of_decidesMem_exception [Nonempty τ] {q : Query (β ⊕ τ) Bool}
    (hq : DecidesMem q) :
    ∃ f : β → τ, Fintype.card β * min (2 * (Fintype.card τ - 1))
        (Fintype.card τ * (Fintype.card τ - 1) / 2) ≤ q.cost (memOracle (excPos f)) := by
  obtain ⟨f, -, himp⟩ := mem_adversary q (fun _ => Finset.univ) [] fun _ => Finset.univ_nonempty
  obtain ⟨D, hD, hc⟩ := himp fun y x hx => by
    rw [List.nil_append]
    exact exists_asked_excZ_of_decidesMem hq f hx
  exact ⟨f, (memObj_init_ge D fun y => (hD y).2).trans hc⟩

end Exception

/-! ## The closed form and the separation -/

/-- The alphabet of the closed form has `n` letters: `⌊(n - 1) / 2⌋` below, the rest above. -/
theorem card_alphabet_mem (n : ℕ) :
    Fintype.card (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)) = n := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

/-- **The arithmetic of the closed form.** With `⌊(n - 1) / 2⌋` letters below and the other
`t ≥ 4` above, the minimum is `2 (t - 1)` and the bound is `2 ⌊(n - 1)² / 4⌋`, for `n ≥ 6`. -/
theorem mem_bound (n : ℕ) (hn : 6 ≤ n) :
    (n - 1) / 2 * min (2 * (n - (n - 1) / 2 - 1))
        ((n - (n - 1) / 2) * (n - (n - 1) / 2 - 1) / 2) = 2 * ((n - 1) ^ 2 / 4) := by
  have hmin : 2 * (n - (n - 1) / 2 - 1) ≤ (n - (n - 1) / 2) * (n - (n - 1) / 2 - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have ht : 4 ≤ n - (n - 1) / 2 := by omega
    generalize n - (n - 1) / 2 = t at ht ⊢
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 4 := ⟨t - 4, by omega⟩
    rw [show s + 4 - 1 = s + 3 by omega]
    nlinarith
  rw [min_eq_left hmin, ← hybrid_bound n]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e1 : (2 * k - 1) / 2 = k - 1 := by omega
    have e2 : 2 * k / 2 = k := by omega
    have e3 : 2 * k - (k - 1) - 1 = k := by omega
    have e4 : 2 * k - k - 1 = k - 1 := by omega
    rw [e1, e2, e3, e4]
    ring
  · have e1 : (2 * k + 1 - 1) / 2 = k := by omega
    have e2 : (2 * k + 1) / 2 = k := by omega
    have e3 : 2 * k + 1 - k - 1 = k := by omega
    rw [e1, e2, e3]
    ring

/-- **The membership bound in closed form.** On `Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)`, an
alphabet of `n ≥ 6` letters, an algorithm that decides from membership asks at least
`2 ⌊(n - 1)² / 4⌋` membership queries against some YES least gate of height at most two. -/
theorem exists_cost_ge_mem (n : ℕ) (hn : 6 ≤ n)
    {q : Query (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)) Bool} (hq : DecidesMem q) :
    ∃ (G : MonotoneGate (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      IsLeastGate G ∧ YesHeightLE G 2 ∧ 2 * ((n - 1) ^ 2 / 4) ≤ q.cost (memOracle G) := by
  have : Nonempty (Fin (n - (n - 1) / 2)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hf⟩ := cost_ge_of_decidesMem_exception hq
  rw [Fintype.card_fin, Fintype.card_fin, mem_bound n hn] at hf
  exact ⟨excPos f, excPos_decidable f, isLeastGate_excPos f, yesHeightLE_excPos f, hf⟩

/-- **The arithmetic of the separation.** For `n ≥ 13`, `3 n + ⌊(n - 2)² / 4⌋` is below
`2 ⌊(n - 1)² / 4⌋`; at `n = 12` it is `61` against `60`. -/
theorem gap_bound {n : ℕ} (hn : 13 ≤ n) : 3 * n + (n - 2) ^ 2 / 4 < 2 * ((n - 1) ^ 2 / 4) := by
  have h2 := hybrid_bound (n - 1)
  rw [show n - 1 - 1 = n - 2 by omega] at h2
  rw [← hybrid_bound n, ← h2]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have e1 : 2 * k / 2 = k := by omega
    have e2 : 2 * k - k - 1 = k - 1 := by omega
    have e3 : (2 * k - 1) / 2 = k - 1 := by omega
    have e4 : 2 * k - 1 - (k - 1) - 1 = k - 1 := by omega
    rw [e1, e2, e3, e4]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    rw [show j + 7 - 1 = j + 6 by omega]
    nlinarith
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : 2 * k + 1 - k - 1 = k := by omega
    have e3 : (2 * k + 1 - 1) / 2 = k := by omega
    have e4 : 2 * k + 1 - 1 - k - 1 = k - 1 := by omega
    rw [e1, e2, e3, e4]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
    rw [show j + 6 - 1 = j + 5 by omega]
    nlinarith

/-- **The least gate and membership differ.** On `Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)`, an
alphabet of `n ≥ 13` letters, some algorithm `q` that decides every monotone gate from its gate
oracle, hence every least gate, asks on every YES least gate `H` of height at most two fewer
queries than every algorithm `m` that decides from membership asks on one such gate `G`: the
worst case of the least gate, at most `3 n + ⌊(n - 2)² / 4⌋`, is below that of membership, at
least `2 ⌊(n - 1)² / 4⌋`. -/
theorem height_two_gap (n : ℕ) (hn : 13 ≤ n) :
    ∃ q : Query (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)) Bool, Decides q ∧
      ∀ m : Query (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)) Bool, DecidesMem m →
        ∃ (G : MonotoneGate (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)))
          (_ : ∀ x s, Decidable (G.Enabled x s)),
          IsLeastGate G ∧ YesHeightLE G 2 ∧
            ∀ (H : MonotoneGate (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)))
              [∀ x s, Decidable (H.Enabled x s)], IsLeastGate H → YesHeightLE H 2 →
                q.cost (oracle H) < m.cost (memOracle G) := by
  obtain ⟨q, hq, hup⟩ :=
    exists_least_height_two_recognizer (Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2))
  simp only [card_alphabet_mem] at hup
  refine ⟨q, hq, fun m hm => ?_⟩
  obtain ⟨G, hGd, hG, hY, hc⟩ := exists_cost_ge_mem n (by omega) hm
  exact ⟨G, hGd, hG, hY, fun H _ hH hYH => (hup H hH hYH).trans_lt ((gap_bound hn).trans_le hc)⟩

end Minerva.Order.PosetRecognitionMembership

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle

/-- info: 'Minerva.Order.PosetRecognitionMembership.DecidesMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.DecidesMem

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_congr

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_leastOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_leastOf

/-- info: 'Minerva.Order.PosetRecognitionMembership.decidesMem_iff_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.decidesMem_iff_least

/-- info: 'Minerva.Order.PosetRecognitionMembership.oracle_eq_memOracle_insert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.oracle_eq_memOracle_insert

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_eq_true_iff_leastOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_eq_true_iff_leastOf

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery.run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery.run

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery.cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery.cost

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery.toQuery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery.toQuery

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery.run_toQuery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery.run_toQuery

/-- info: 'Minerva.Order.PosetRecognitionMembership.MemQuery.cost_toQuery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.MemQuery.cost_toQuery

/-- info: 'Minerva.Order.PosetRecognitionMembership.excPos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.excOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.excOne

/-- info: 'Minerva.Order.PosetRecognitionMembership.excZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.excZ

/-- info: 'Minerva.Order.PosetRecognitionMembership.excPos_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.excPos_decidable

/-- info: 'Minerva.Order.PosetRecognitionMembership.excOne_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.excOne_decidable

/-- info: 'Minerva.Order.PosetRecognitionMembership.reachable_excPos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.reachable_excPos_iff

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_excPos_eq_excGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_excPos_eq_excGate

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_excPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.interClosed_excPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.interClosed_excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.isLeastGate_excPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.isLeastGate_excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.heightLE_excPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.heightLE_excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.yesHeightLE_excPos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.yesHeightLE_excPos

/-- info: 'Minerva.Order.PosetRecognitionMembership.not_reachable_excZ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.not_reachable_excZ

/-- info: 'Minerva.Order.PosetRecognitionMembership.reachable_excOne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.reachable_excOne_iff

/-- info: 'Minerva.Order.PosetRecognitionMembership.memOracle_excOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.memOracle_excOne

/-- info: 'Minerva.Order.PosetRecognitionMembership.not_interClosed_excOne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.not_interClosed_excOne

/-- info: 'Minerva.Order.PosetRecognitionMembership.exists_asked_excZ_of_decidesMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.exists_asked_excZ_of_decidesMem

/-- info: 'Minerva.Order.PosetRecognitionMembership.cost_ge_of_decidesMem_exception' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.cost_ge_of_decidesMem_exception

/-- info: 'Minerva.Order.PosetRecognitionMembership.card_alphabet_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.card_alphabet_mem

/-- info: 'Minerva.Order.PosetRecognitionMembership.mem_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.mem_bound

/-- info: 'Minerva.Order.PosetRecognitionMembership.exists_cost_ge_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.exists_cost_ge_mem

/-- info: 'Minerva.Order.PosetRecognitionMembership.gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.gap_bound

/-- info: 'Minerva.Order.PosetRecognitionMembership.height_two_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionMembership.height_two_gap
