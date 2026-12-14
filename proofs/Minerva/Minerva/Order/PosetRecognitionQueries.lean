import Minerva.Order.PosetRecognition
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Gate queries for poset recognition: a quadratic test and quadratic lower bounds

The question. `PosetRecognition` decides from gate queries whether the reachable
family of a monotone gate is closed under intersection, with at most `3 · n³` queries,
and states no lower bound (register Q355). How many queries are needed?

What the module owns:

* the model: `Query α β`, an algorithm that stops with a value or asks whether the gate
  enables a letter at a set and continues with the answer; `run`, the asked queries
  `asked` and their number `cost` against an oracle; sequencing with `run_bind` and
  `cost_bind`; `asked_congr`: oracles that agree on the asked queries give the same run;
  `Decides q`: against every monotone gate, `q` answers whether the reachable family is
  closed under intersection;
* the lower bound: on `β ⊕ τ`, the reference gate `base` (letters of `β` free, a letter
  of `τ` needs all of `β`) is a poset antimatroid (`interClosed_base`); the gate
  `alt x i j`, where `x` needs all of `β` except `i` or all except `j`, is not
  (`not_interClosed_alt`); the two differ only at queries about `x` at a set that
  misses exactly `i` or exactly `j` from `β`; so a deciding algorithm asks at least
  `card τ * (card β - 1)` queries against `base` (`cost_ge_of_decides`), and on `n`
  letters at least `⌊n / 2⌋ * (⌈n / 2⌉ - 1)` against some gate (`exists_cost_ge`);
* the sharper lower bound: `altDep x y z`, where the dependent letter `x` also needs
  `y` or `z`, and `altFree i j k`, where the free letter `i` needs `j` or `k`, are not
  poset antimatroids (`not_interClosed_altDep`, `not_interClosed_altFree`) and differ
  from `base` only about `x` at a set containing all of `β` (`oracle_altDep`) and only
  about `i` (`oracle_altFree`); the three classes of queries, `Region`, are pairwise
  disjoint (`region_disjoint`), and disjoint classes that are all asked are at most as
  many as the queries (`card_le_length_of_hit`); so with at least three letters on each
  side a deciding algorithm asks at least `card β * (card τ + 1)` queries against
  `base` (`cost_ge_of_decides_sharp`), which is `⌊(n + 1)² / 4⌋` on `n ≥ 6` letters
  (`sharp_bound`, `exists_cost_ge_sharp`);
* the certified lower bound: `Certified o pos q` says that against the oracle `o` the
  algorithm `q` asks only at sets reachable for `leastGate pos`, the least monotone gate
  with the positive answers received so far; `wordGate w`, the chain of a word, is a
  poset antimatroid (`interClosed_wordGate`) whose reachable sets are sets of prefixes
  (`exists_prefix_of_reachable_wordGate`), and `forkGate w u v t` is not
  (`not_interClosed_forkGate`); the adversary keeps a word and the candidates for its
  next letter (`IsStage`), refuses each candidate while another remains and accepts the
  last (`exists_answer`), and while `stageBound` is positive a chain and a fork both
  agree with every answer (`exists_fork`); so an algorithm that decides, and is
  certified on every poset antimatroid, asks at least `n (n + 1) / 2 - 4` queries
  against some gate on `n ≥ 3` letters (`cost_ge_stageBound`,
  `cost_ge_of_decides_certified`, `exists_cost_ge_certified`);
* the lower bound with leading coefficient `1 / 2` for every algorithm: for `f : β → τ`
  the exception gate `excGate f` enables a letter `x` of `τ` at a set that holds every `y`
  with `f y ≠ x`, or two letters of `τ` other than `x`; it is a poset antimatroid whose
  order puts `y` below `x` unless `x = f y` (`reachable_excGate_iff`,
  `interClosed_excGate`); `excAlt f y x`, which also enables `x` at the letters of `β`
  without `y` together with `f y`, is not (`not_interClosed_excAlt`), and differs from
  `excGate f` only about `x` at a set of `ExcClass y (f y) x` (`oracle_excAlt`), so a
  deciding algorithm asks there (`excHit_of_decides`): it must name the exception of `y`;
  the adversary keeps candidates `C y` for `f y`, removes a candidate that is asked, and
  removes a candidate once more than `θ` queries have bet on it (`ExcInv`,
  `exists_excAnswers`); the potential `excPot` falls by at most `θ + 2` per query
  (`exc_adversary`); so against some `excGate f` the algorithm asks at least
  `card β * ((card τ - 1) (θ + 1) + (θ + 2) (card τ - 1 - θ)) / (θ + 2)` queries
  (`cost_ge_of_decides_exception`), which on `2 (k² + 1)` letters with `θ = k - 2` is
  `2 (k² + 1) (k² - k + 1)`, that is `n² / 2 - n k` (`exists_cost_ge_exception`);
* the lower bound with a linear deficit: the hybrid gate `hybGate f` has the reachable sets
  of `excGate f` (`reachable_hybGate_iff`, `interClosed_hybGate`) and also enables a letter
  `x` of `τ` at a set that holds it, or every letter of `β` but some `y` and a letter
  `u ≠ x` of `τ` other than `f y`; `hybAlt f y x`, which also enables `x` at the letters of
  `β` without `y` together with `f y`, is not a poset antimatroid (`not_interClosed_hybAlt`)
  and differs from `hybGate f` only about `x` at the needle set `HybClass y (f y)`
  (`oracle_hybAlt`), so a deciding algorithm asks there (`hybHit_of_decides`); the adversary
  keeps candidates `C y` for `f y`; at a needle set of `y` under `u` it removes `u` while
  another candidate remains and answers `false` otherwise, and at a query about `x` decided
  by the lower condition it removes `x` for a letter that the set misses (`HybInv`,
  `exists_hybAnswers`); the potential `hybPot` falls by at most one per query
  (`hyb_adversary`); so against some `hybGate f` the algorithm asks at least
  `2 (card β) (card τ - 1)` queries (`cost_ge_of_decides_hybrid`), which on
  `Fin (n / 2) ⊕ Fin (n - n / 2)` is `2 ⌊(n - 1)² / 4⌋` for every `n ≥ 1`
  (`hybrid_bound`, `exists_cost_ge_hybrid`, `card_alphabet_hybrid`);
* the upper bound: `pass`, the greedy pass over a word, keeps the executed word legal
  (`pass_legal`) and executes every legal subword (`pass_complete`); `recognize elems`
  saturates by `n` sweeps and keeps the legal word `w`, then for each letter `e` runs
  one pass over `w` without `e` and tests that the result is a fixed point (`quiet`),
  then for each live letter runs one pass over its needs-set; `recognize_decides`: the
  test is exact; `cost_recognize_le`: at most `4 · n²` queries for a list of `n`
  letters; `exists_quadratic`: the statement on `Fin n`;
* the decided rows: the chain passes with 18 queries, the disjunction fails, the gate
  of `three` fails; on two free letters and one dependent letter the reference gate
  passes and the changed gate fails (`chain_row`, `or_row`, `three_row`,
  `adversary_row`).

Why one pass suffices. In a poset antimatroid, filtering a legal word to a reachable
set keeps it legal (`FencePosetCriterion.legal_filter_of_principal`), so one pass over
`w` without `e` returns the saturation avoiding `e`, and one pass over a needs-set
executes all of it. For a gate that is not a poset antimatroid a pass may stop early;
then a fixed-point test or a needs-set test fails, and the answer `false` is correct.
When every fixed-point test passes, the passes have returned the saturations
(`satPass_eq_of_quiet`), and the remaining tests are those of `posetCheck`.

Non-claims. The cost counts gate queries only; set operations, membership tests and
the size of the algorithm are not counted. The bounds are `⌊(n + 1)² / 4⌋` for `n ≥ 6`
(`⌊n / 2⌋ (⌈n / 2⌉ - 1)` for every `n`), `n² / 2 - n k` on `n = 2 (k² + 1)` letters, and
`4 n²`, so the order is `n²`; the constant is not determined. The sharper bound keeps
the leading coefficient `1 / 4`. The hybrid bound `2 ⌊(n - 1)² / 4⌋` has `1 / 2` for every
algorithm and holds for every `n ≥ 1`, with a linear deficit. The exception bound, with a
deficit of order `n √n`, is kept for its gate. Its closed form is stated on `2 (k² + 1)`
letters only; for other alphabets the bound is `cost_ge_of_decides_exception` with its
parameters, and no closed form in `n` alone is a Lean statement. The gates of the exception
and the hybrid bounds depend on the algorithm; no single hard gate is exhibited. The
certified bound, `n (n + 1) / 2 - 4`, has the same leading coefficient with a linear
deficit and holds for certified algorithms only. That `recognize` is certified, or that
some deciding algorithm is, is not a Lean statement of this module. The
bound `n + 2` of packet, which is larger at `n = 3` and `n = 4`, is not a Lean
statement. The first two lower bounds are stated
on `Fin (n - n / 2) ⊕ Fin (n / 2)`, the hybrid bound on `Fin (n / 2) ⊕ Fin (n - n / 2)`,
and the upper bound on `Fin n`; the relabeling
between alphabets of `n` letters is not a Lean statement. The lower bounds are for
deterministic algorithms; the first two are proved against the reference gate and the
certified, the exception and the hybrid bounds against a gate that depends on the
algorithm; no
randomized or
average-case statement is made. A query may name any set, reachable or not. The test
asks only at sets that are reachable in the gate at hand, and a lower bound for all
algorithms covers the algorithms with that restriction, so both bounds also hold when
only such queries are allowed; that reading is not a separate Lean statement. Nothing is
stated about shelling, double shelling or convex dimension. `recognize` runs every
needs-set test even after a fixed-point test has failed.

Citations. The reference test is the report, ND13, as mechanized in
`PosetRecognition`. The one-pass schedule and the adversary are deductions made here.
The two further alternatives come from the audit of packet. The hidden chain and
its fork are the adversary of packet; the potential `stageBound` and the induction
on the algorithm are deductions made here. The exception gate, its threshold clause and
its adversary are deductions made here; no source for them is known to us. The hybrid gate
and its bound are the paper argument of packet, mechanized here.
-/

namespace Minerva.Order.PosetRecognitionQueries

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion
open Minerva.Order.PosetRecognition
open scoped List

/-! ## Query algorithms -/

section Model

variable {α : Type*} {β γ : Type*}

/-- A query algorithm over gates on `α` with answers in `β`: stop with a value, or ask
whether the gate enables a letter at a set and continue with the answer. -/
inductive Query (α : Type*) (β : Type*)
  | done (b : β)
  | ask (x : α) (S : Finset α) (next : Bool → Query α β)

namespace Query

/-- The value of the algorithm against an oracle. -/
def run (o : α → Finset α → Bool) : Query α β → β
  | done b => b
  | ask x S next => run o (next (o x S))

/-- The queries that the algorithm asks against an oracle, in order. -/
def asked (o : α → Finset α → Bool) : Query α β → List (α × Finset α)
  | done _ => []
  | ask x S next => (x, S) :: asked o (next (o x S))

/-- The number of queries against an oracle. -/
def cost (o : α → Finset α → Bool) (q : Query α β) : ℕ :=
  (asked o q).length

/-- Sequencing. -/
def bind : Query α β → (β → Query α γ) → Query α γ
  | done b, f => f b
  | ask x S next, f => ask x S fun a => bind (next a) f

theorem run_bind (o : α → Finset α → Bool) (f : β → Query α γ) :
    ∀ q : Query α β, run o (bind q f) = run o (f (run o q))
  | done _ => rfl
  | ask x S next => run_bind o f (next (o x S))

theorem asked_bind (o : α → Finset α → Bool) (f : β → Query α γ) :
    ∀ q : Query α β, asked o (bind q f) = asked o q ++ asked o (f (run o q))
  | done _ => rfl
  | ask x S next => congrArg ((x, S) :: ·) (asked_bind o f (next (o x S)))

theorem cost_bind (o : α → Finset α → Bool) (f : β → Query α γ) (q : Query α β) :
    cost o (bind q f) = cost o q + cost o (f (run o q)) := by
  rw [cost, asked_bind, List.length_append]
  rfl

/-- Two oracles that agree on the queries asked against the first give the same
queries and the same value. -/
theorem asked_congr {o o' : α → Finset α → Bool} :
    ∀ q : Query α β, (∀ p ∈ asked o q, o' p.1 p.2 = o p.1 p.2) →
      asked o' q = asked o q ∧ run o' q = run o q
  | done _, _ => ⟨rfl, rfl⟩
  | ask x S next, h => by
    have hx : o' x S = o x S := h (x, S) List.mem_cons_self
    have ih := asked_congr (next (o x S)) fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [asked, run, hx]
    exact ⟨congrArg ((x, S) :: ·) ih.1, ih.2⟩

end Query

variable [DecidableEq α]

/-- The oracle of a gate. -/
def oracle (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] : α → Finset α → Bool :=
  fun x S => decide (G.Enabled x S)

/-- The algorithm decides poset antimatroids: against every monotone gate it answers
whether the reachable family is closed under intersection. -/
def Decides (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
    q.run (oracle G) = true ↔ InterClosed (family (monotone_locallyPersistent G))

end Model

/-! ## The adversary -/

section Adversary

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ] [Fintype β]

/-- The reference gate on `β ⊕ τ`: a letter of `β` is always enabled, a letter of `τ`
needs every letter of `β`. -/
def base (β τ : Type*) [DecidableEq β] [DecidableEq τ] : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr _, S => ∀ b : β, .inl b ∈ S
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr _, _, _, hst, h => fun b => hst (h b)

/-- The gate that differs from the reference at one letter `x` of `τ`: `x` needs every
letter of `β` except `i`, or every letter except `j`. -/
def alt (x : τ) (i j : β) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr y, S =>
      if y = x then (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S
      else ∀ b : β, .inl b ∈ S
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr y, s, t, hst, h => by
      by_cases hy : y = x
      · simp only [hy, if_true] at h ⊢
        exact h.imp (fun h b hb => hst (h b hb)) fun h b hb => hst (h b hb)
      · simp only [hy, if_false] at h ⊢
        exact fun b => hst (h b)

instance base_decidable : ∀ (y : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((base β τ).Enabled y S)
  | .inl _, _ => isTrue trivial
  | .inr _, S => inferInstanceAs (Decidable (∀ b : β, .inl b ∈ S))

instance alt_decidable (x : τ) (i j : β) : ∀ (y : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((alt x i j).Enabled y S)
  | .inl _, _ => isTrue trivial
  | .inr y, S => inferInstanceAs (Decidable (if y = x then
      (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S
      else ∀ b : β, .inl b ∈ S))

omit [Fintype β] in
/-- The reachable sets of the reference gate: a letter of `τ` comes with all of `β`. -/
theorem reachable_base_iff (S : Finset (β ⊕ τ)) :
    Reachable (base β τ).Enabled S ↔ ∀ y : τ, .inr y ∈ S → ∀ b : β, .inl b ∈ S := by
  classical
  constructor
  · intro h
    induction h with
    | empty => exact fun y hy => absurd hy (Finset.notMem_empty _)
    | @insert s x _ _ hen ih =>
      intro y hy b
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact Finset.mem_insert_of_mem (hen b)
      · exact Finset.mem_insert_of_mem (ih y hy b)
  · intro h
    have h1 : Reachable (base β τ).Enabled (∅ ∪ S.filter fun z => z.isLeft) :=
      reachable_union_enabled (base β τ) Reachable.empty _ fun z hz => by
        obtain ⟨-, hl⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => trivial
        | inr y => simp at hl
    have h2 := reachable_union_enabled (base β τ) h1 (S.filter fun z => z.isRight)
      fun z hz => by
        obtain ⟨hzS, hr⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => simp at hr
        | inr y =>
          intro b
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h y hzS b, rfl⟩)
    have hS : (∅ ∪ S.filter fun z => z.isLeft) ∪ (S.filter fun z => z.isRight) = S := by
      ext z
      cases z <;> simp
    rwa [hS] at h2

omit [Fintype β] in
/-- The reference gate is a poset antimatroid. -/
theorem interClosed_base :
    InterClosed (family (monotone_locallyPersistent (base β τ))) := by
  intro A B hA hB
  have hA : Reachable (base β τ).Enabled A := hA
  have hB : Reachable (base β τ).Enabled B := hB
  show Reachable (base β τ).Enabled (A ∩ B)
  rw [reachable_base_iff] at hA hB ⊢
  intro y hy b
  rw [Finset.mem_inter] at hy ⊢
  exact ⟨hA y hy.1 b, hB y hy.2 b⟩

/-- The changed gate is not a poset antimatroid: the two sets that enable `x` are
reachable with `x`, and their intersection is not. -/
theorem not_interClosed_alt (x : τ) {i j : β} (hij : i ≠ j) :
    ¬InterClosed (family (monotone_locallyPersistent (alt x i j))) := by
  classical
  intro hi
  have hinv : ∀ S, Reachable (alt x i j).Enabled S → .inr x ∈ S →
      (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have hen' : (∀ b : β, b ≠ i → .inl b ∈ s) ∨ ∀ b : β, b ≠ j → .inl b ∈ s := by
          simpa [alt] using hen
        exact hen'.imp (fun h b hb => Finset.mem_insert_of_mem (h b hb))
          fun h b hb => Finset.mem_insert_of_mem (h b hb)
      · exact (ih hx).imp (fun h b hb => Finset.mem_insert_of_mem (h b hb))
          fun h b hb => Finset.mem_insert_of_mem (h b hb)
  have hside : ∀ k : β, (k = i ∨ k = j) →
      Reachable (alt x i j).Enabled
        (insert (.inr x) ((Finset.univ.erase k).image Sum.inl)) := by
    intro k hk
    have h1 : Reachable (alt x i j).Enabled (∅ ∪ (Finset.univ.erase k).image Sum.inl) :=
      reachable_union_enabled (alt x i j) Reachable.empty _ fun z hz => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
        trivial
    rw [Finset.empty_union] at h1
    refine Reachable.insert h1 (by simp) ?_
    have hmem : ∀ b : β, b ≠ k → (Sum.inl b : β ⊕ τ) ∈ (Finset.univ.erase k).image Sum.inl :=
      fun b hb => Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩, rfl⟩
    show (alt x i j).Enabled (.inr x) _
    simp only [alt, if_true]
    rcases hk with rfl | rfl
    · exact .inl hmem
    · exact .inr hmem
  have hinter := hi _ _ (hside i (.inl rfl)) (hside j (.inr rfl))
  have hx : (Sum.inr x : β ⊕ τ) ∈ insert (.inr x) ((Finset.univ.erase i).image Sum.inl) ∩
      insert (.inr x) ((Finset.univ.erase j).image Sum.inl) := by simp
  rcases hinv _ hinter hx with h | h
  · have := h j (Ne.symm hij)
    simp at this
  · have := h i hij
    simp at this

/-! ### One more query for each letter -/

variable (τ) in
/-- The gate that differs from the reference at one free letter `i`: `i` needs `j` or
`k`. -/
def altFree (i j k : β) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl b, S => b = i → .inl j ∈ S ∨ .inl k ∈ S
    | .inr _, S => ∀ b : β, .inl b ∈ S
  mono
    | .inl _, _, _, hst, h => fun hb => (h hb).imp (fun h => hst h) fun h => hst h
    | .inr _, _, _, hst, h => fun b => hst (h b)

variable (β) in
/-- The gate that differs from the reference at one dependent letter `x`: besides all
of `β`, `x` needs `y` or `z`. -/
def altDep (x y z : τ) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr w, S => (∀ b : β, .inl b ∈ S) ∧ (w = x → .inr y ∈ S ∨ .inr z ∈ S)
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr _, _, _, hst, h =>
      ⟨fun b => hst (h.1 b), fun hw => (h.2 hw).imp (fun h => hst h) fun h => hst h⟩

instance altFree_decidable (i j k : β) : ∀ (y : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((altFree τ i j k).Enabled y S)
  | .inl b, S => inferInstanceAs (Decidable (b = i → .inl j ∈ S ∨ .inl k ∈ S))
  | .inr _, S => inferInstanceAs (Decidable (∀ b : β, .inl b ∈ S))

instance altDep_decidable (x y z : τ) : ∀ (w : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((altDep β x y z).Enabled w S)
  | .inl _, _ => isTrue trivial
  | .inr w, S => inferInstanceAs
      (Decidable ((∀ b : β, .inl b ∈ S) ∧ (w = x → .inr y ∈ S ∨ .inr z ∈ S)))

/-- The gate changed at the free letter `i` answers as the reference does at every
other letter. -/
theorem oracle_altFree (i j k : β) {y : β ⊕ τ} (hy : y ≠ .inl i) (S : Finset (β ⊕ τ)) :
    oracle (altFree τ i j k) y S = oracle (base β τ) y S := by
  cases y with
  | inl b =>
    refine decide_eq_decide.mpr ?_
    show (b = i → .inl j ∈ S ∨ .inl k ∈ S) ↔ True
    exact iff_true_intro fun hb => absurd (congrArg Sum.inl hb) hy
  | inr y => rfl

/-- The gate changed at the dependent letter `x` answers as the reference does, except
about `x` at a set that contains all of `β`. -/
theorem oracle_altDep (x y z : τ) {w : β ⊕ τ} {S : Finset (β ⊕ τ)}
    (hw : w = .inr x → ¬∀ b : β, .inl b ∈ S) :
    oracle (altDep β x y z) w S = oracle (base β τ) w S := by
  cases w with
  | inl b => rfl
  | inr v =>
    refine decide_eq_decide.mpr ?_
    show (∀ b : β, .inl b ∈ S) ∧ (v = x → .inr y ∈ S ∨ .inr z ∈ S) ↔ ∀ b : β, .inl b ∈ S
    refine ⟨fun h => h.1, fun h => ⟨h, fun hv => absurd h (hw (congrArg Sum.inr hv))⟩⟩

omit [Fintype β] in
/-- The gate changed at a free letter is not a poset antimatroid: `i` is reachable
after `j` and after `k`, and not alone. -/
theorem not_interClosed_altFree {i j k : β} (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    ¬InterClosed (family (monotone_locallyPersistent (altFree τ i j k))) := by
  classical
  intro hi
  have hinv : ∀ S, Reachable (altFree τ i j k).Enabled S → (.inl i : β ⊕ τ) ∈ S →
      (.inl j : β ⊕ τ) ∈ S ∨ (.inl k : β ⊕ τ) ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (hen rfl).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · exact (ih hx).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  have hside : ∀ m : β, m ≠ i → (m = j ∨ m = k) →
      Reachable (altFree τ i j k).Enabled (insert (.inl i) {(.inl m : β ⊕ τ)}) := by
    intro m hmi hm
    have h1 : Reachable (altFree τ i j k).Enabled (insert (.inl m) (∅ : Finset (β ⊕ τ))) :=
      Reachable.insert Reachable.empty (Finset.notMem_empty _) fun h => absurd h hmi
    rw [insert_empty_eq] at h1
    refine Reachable.insert h1 (by simpa using Ne.symm hmi) fun _ => ?_
    rcases hm with rfl | rfl
    · exact .inl (Finset.mem_singleton_self _)
    · exact .inr (Finset.mem_singleton_self _)
  have hinter := hi _ _ (hside j hji (.inl rfl)) (hside k hki (.inr rfl))
  have hx : (Sum.inl i : β ⊕ τ) ∈
      (insert (Sum.inl i) {Sum.inl j} ∩ insert (Sum.inl i) {Sum.inl k} : Finset (β ⊕ τ)) := by
    simp
  rcases hinv _ hinter hx with h | h
  · simp [hji, hjk] at h
  · simp [hki, Ne.symm hjk] at h

/-- The gate changed at a dependent letter is not a poset antimatroid: `x` is reachable
after `β` with `y` and after `β` with `z`, and not after `β` alone. -/
theorem not_interClosed_altDep {x y z : τ} (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z) :
    ¬InterClosed (family (monotone_locallyPersistent (altDep β x y z))) := by
  classical
  intro hi
  have hinv : ∀ S, Reachable (altDep β x y z).Enabled S → (.inr x : β ⊕ τ) ∈ S →
      (.inr y : β ⊕ τ) ∈ S ∨ (.inr z : β ⊕ τ) ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s w _ _ hen ih =>
      intro hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (hen.2 rfl).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · exact (ih hx).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  have hall : ∀ b : β, (Sum.inl b : β ⊕ τ) ∈ Finset.univ.image Sum.inl :=
    fun b => Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
  have hside : ∀ m : τ, m ≠ x → (m = y ∨ m = z) →
      Reachable (altDep β x y z).Enabled
        (insert (.inr x) (insert (.inr m) (Finset.univ.image Sum.inl))) := by
    intro m hmx hm
    have h0 : Reachable (altDep β x y z).Enabled (∅ ∪ Finset.univ.image Sum.inl) :=
      reachable_union_enabled (altDep β x y z) Reachable.empty _ fun w hw => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hw
        trivial
    rw [Finset.empty_union] at h0
    have h1 : Reachable (altDep β x y z).Enabled
        (insert (.inr m) (Finset.univ.image Sum.inl)) :=
      Reachable.insert h0 (by simp) ⟨hall, fun h => absurd h hmx⟩
    refine Reachable.insert h1 (by simp [Ne.symm hmx])
      ⟨fun b => Finset.mem_insert_of_mem (hall b), fun _ => ?_⟩
    rcases hm with rfl | rfl
    · exact .inl (Finset.mem_insert_self _ _)
    · exact .inr (Finset.mem_insert_self _ _)
  have hinter := hi _ _ (hside y hyx (.inl rfl)) (hside z hzx (.inr rfl))
  have hx : (Sum.inr x : β ⊕ τ) ∈
      insert (.inr x) (insert (.inr y) (Finset.univ.image Sum.inl)) ∩
        insert (.inr x) (insert (.inr z) (Finset.univ.image Sum.inl)) := by simp
  rcases hinv _ hinter hx with h | h
  · simp [hyx, hyz] at h
  · simp [hzx, Ne.symm hyz] at h

variable [Fintype τ]

/-- Pairwise disjoint classes, each with a member in the list, are at most as many as
the list is long. -/
theorem card_le_length_of_hit {ι κ : Type*} (I : Finset ι) (l : List κ) (R : ι → κ → Prop)
    (hhit : ∀ i ∈ I, ∃ p ∈ l, R i p)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, ∀ p, R i p → R j p → i = j) : I.card ≤ l.length := by
  classical
  have h : I.attach.card ≤ l.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i => (hhit i.1 i.2).choose) ?_ ?_
    · intro i _
      exact List.mem_toFinset.mpr (hhit i.1 i.2).choose_spec.1
    · intro i _ j _ hij
      have hj := (hhit j.1 j.2).choose_spec.2
      have hij' : (hhit i.1 i.2).choose = (hhit j.1 j.2).choose := hij
      rw [← hij'] at hj
      exact Subtype.ext (hdisj i.1 i.2 j.1 j.2 _ (hhit i.1 i.2).choose_spec.2 hj)
  calc I.card = I.attach.card := Finset.card_attach.symm
    _ ≤ l.toFinset.card := h
    _ ≤ l.length := List.toFinset_card_le l

/-- The list asks about the dependent letter `x` at a set that misses exactly `i` from
`β`. -/
def Hit (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (x : τ) (i : β) : Prop :=
  ∃ S : Finset (β ⊕ τ), ((Sum.inr x : β ⊕ τ), S) ∈ l ∧ ∀ b : β, .inl b ∈ S ↔ b ≠ i

/-- Against the reference gate a deciding algorithm asks about each dependent letter at
a set that misses exactly `i` from `β`, for all but one `i`. -/
theorem exists_hits {q : Query (β ⊕ τ) Bool} (hq : Decides q) :
    ∃ I : Finset (τ × β), (∀ p ∈ I, Hit (q.asked (oracle (base β τ))) p.1 p.2) ∧
      Fintype.card τ * (Fintype.card β - 1) ≤ I.card := by
  classical
  set l := q.asked (oracle (base β τ)) with hl
  refine ⟨Finset.univ.filter fun p : τ × β => Hit l p.1 p.2,
    fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  -- At most one `i` is not hit, for each `x`.
  have hmiss : ∀ x : τ, (Finset.univ.filter fun i => ¬Hit l x i).card ≤ 1 := by
    intro x
    rw [Finset.card_le_one]
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    by_contra hij
    have hagree : ∀ p ∈ l, oracle (alt x i j) p.1 p.2 = oracle (base β τ) p.1 p.2 := by
      rintro ⟨y, S⟩ hp
      cases y with
      | inl b => rfl
      | inr y =>
        by_cases hy : y = x
        · subst hy
          refine decide_eq_decide.mpr ?_
          show (if y = y then (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S
            else ∀ b : β, .inl b ∈ S) ↔ ∀ b : β, .inl b ∈ S
          rw [if_pos rfl]
          constructor
          · rintro (h | h)
            · by_contra hall
              refine hi.2 ⟨S, hp, fun b => ⟨fun hb hbi => hall fun c => ?_, h b⟩⟩
              by_cases hc : c = i
              · rw [hc, ← hbi]
                exact hb
              · exact h c hc
            · by_contra hall
              refine hj.2 ⟨S, hp, fun b => ⟨fun hb hbj => hall fun c => ?_, h b⟩⟩
              by_cases hc : c = j
              · rw [hc, ← hbj]
                exact hb
              · exact h c hc
          · exact fun h => .inl fun b _ => h b
        · refine decide_eq_decide.mpr ?_
          show (if y = x then (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S
            else ∀ b : β, .inl b ∈ S) ↔ ∀ b : β, .inl b ∈ S
          rw [if_neg hy]
    have hrun := (Query.asked_congr q hagree).2
    have hbase : q.run (oracle (base β τ)) = true := (hq (base β τ)).mpr interClosed_base
    rw [← hrun] at hbase
    exact not_interClosed_alt x hij ((hq (alt x i j)).mp hbase)
  have hhit : ∀ x : τ, Fintype.card β - 1 ≤ (Finset.univ.filter fun i => Hit l x i).card := by
    intro x
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
      fun i => Hit l x i
    rw [Finset.card_univ] at this
    have := hmiss x
    omega
  rw [Finset.card_filter, Fintype.sum_prod_type]
  calc Fintype.card τ * (Fintype.card β - 1)
      = ∑ _x : τ, (Fintype.card β - 1) := by simp
    _ ≤ ∑ x : τ, (Finset.univ.filter fun i => Hit l x i).card :=
        Finset.sum_le_sum fun x _ => hhit x
    _ = _ := Finset.sum_congr rfl fun x _ => Finset.card_filter _ _

/-- The classes of queries that a deciding algorithm asks against the reference gate:
about a dependent letter at a set that misses exactly one letter of `β`; about a
dependent letter at a set that contains all of `β`; about a free letter. -/
def Region : (τ × β) ⊕ (τ ⊕ β) → (β ⊕ τ) × Finset (β ⊕ τ) → Prop
  | .inl p, r => r.1 = .inr p.1 ∧ ∀ b : β, .inl b ∈ r.2 ↔ b ≠ p.2
  | .inr (.inl x), r => r.1 = .inr x ∧ ∀ b : β, .inl b ∈ r.2
  | .inr (.inr i), r => r.1 = .inl i

omit [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- The classes are pairwise disjoint. -/
theorem region_disjoint : ∀ (a a' : (τ × β) ⊕ (τ ⊕ β)) (r : (β ⊕ τ) × Finset (β ⊕ τ)),
    Region a r → Region a' r → a = a'
  | .inl p, .inl p', r, h, h' => by
    refine congrArg Sum.inl (Prod.ext (Sum.inr.inj (h.1.symm.trans h'.1)) ?_)
    by_contra hne
    exact ((h.2 p.2).mp ((h'.2 p.2).mpr hne)) rfl
  | .inl p, .inr (.inl _), _, h, h' => absurd rfl ((h.2 p.2).mp (h'.2 p.2))
  | .inl _, .inr (.inr _), _, h, h' => nomatch h.1.symm.trans h'
  | .inr (.inl _), .inl p', _, h, h' => absurd rfl ((h'.2 p'.2).mp (h.2 p'.2))
  | .inr (.inl _), .inr (.inl _), _, h, h' =>
    congrArg (Sum.inr ∘ Sum.inl) (Sum.inr.inj (h.1.symm.trans h'.1))
  | .inr (.inl _), .inr (.inr _), _, h, h' => nomatch h.1.symm.trans h'
  | .inr (.inr _), .inl _, _, h, h' => nomatch h.symm.trans h'.1
  | .inr (.inr _), .inr (.inl _), _, h, h' => nomatch h.symm.trans h'.1
  | .inr (.inr _), .inr (.inr _), _, h, h' =>
    congrArg (Sum.inr ∘ Sum.inr) (Sum.inl.inj (h.symm.trans h'))

/-- **The lower bound.** An algorithm that decides poset antimatroids on `β ⊕ τ` asks
at least `card τ * (card β - 1)` queries against the reference gate: for each letter
`x` of `τ`, it must ask about `x` at a set that misses exactly `i` from `β`, for all
but one `i`. -/
theorem cost_ge_of_decides {q : Query (β ⊕ τ) Bool} (hq : Decides q) :
    Fintype.card τ * (Fintype.card β - 1) ≤ q.cost (oracle (base β τ)) := by
  obtain ⟨I, hI, hcard⟩ := exists_hits hq
  refine hcard.trans (card_le_length_of_hit I _ (fun p => Region (.inl p)) ?_ ?_)
  · intro p hp
    obtain ⟨S, hS, hb⟩ := hI p hp
    exact ⟨(.inr p.1, S), hS, rfl, hb⟩
  · intro p _ p' _ r h h'
    exact Sum.inl.inj (region_disjoint _ _ r h h')

omit [Fintype τ] in
/-- Among at least three letters, two further distinct letters beside a given one. -/
theorem exists_two_ne {γ : Type*} [Fintype γ] [DecidableEq γ] (h : 3 ≤ Fintype.card γ)
    (a : γ) : ∃ b c : γ, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  have h2 : 1 < (Finset.univ.erase a).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp h2
  exact ⟨b, c, (Finset.mem_erase.mp hb).1, (Finset.mem_erase.mp hc).1, hbc⟩

/-- **The sharper lower bound.** With at least three free and three dependent letters,
an algorithm that decides poset antimatroids asks at least `card β * (card τ + 1)`
queries against the reference gate. Beside the queries of `cost_ge_of_decides`, it asks
about each dependent letter at a set that contains all of `β` (else that letter could
need one of two further dependent letters), and about each free letter (else that
letter could need one of two further free letters). -/
theorem cost_ge_of_decides_sharp {q : Query (β ⊕ τ) Bool} (hq : Decides q)
    (hβ : 3 ≤ Fintype.card β) (hτ : 3 ≤ Fintype.card τ) :
    Fintype.card β * (Fintype.card τ + 1) ≤ q.cost (oracle (base β τ)) := by
  classical
  set l := q.asked (oracle (base β τ)) with hl
  have hbase : q.run (oracle (base β τ)) = true := (hq (base β τ)).mpr interClosed_base
  have hdep : ∀ x : τ, ∃ p ∈ l, Region (.inr (.inl x)) p := by
    intro x
    by_contra hno
    obtain ⟨y, z, hyx, hzx, hyz⟩ := exists_two_ne hτ x
    have hagree : ∀ p ∈ l, oracle (altDep β x y z) p.1 p.2 = oracle (base β τ) p.1 p.2 :=
      fun p hp => oracle_altDep x y z fun hx hall => hno ⟨p, hp, hx, hall⟩
    rw [← (Query.asked_congr q hagree).2] at hbase
    exact not_interClosed_altDep hyx hzx hyz ((hq (altDep β x y z)).mp hbase)
  have hfree : ∀ i : β, ∃ p ∈ l, Region (.inr (.inr i) : (τ × β) ⊕ (τ ⊕ β)) p := by
    intro i
    by_contra hno
    obtain ⟨j, k, hji, hki, hjk⟩ := exists_two_ne hβ i
    have hagree : ∀ p ∈ l, oracle (altFree τ i j k) p.1 p.2 = oracle (base β τ) p.1 p.2 :=
      fun p hp => oracle_altFree i j k (fun hi => hno ⟨p, hp, hi⟩) p.2
    rw [← (Query.asked_congr q hagree).2] at hbase
    exact not_interClosed_altFree hji hki hjk ((hq (altFree τ i j k)).mp hbase)
  obtain ⟨I, hI, hcard⟩ := exists_hits hq
  have hle : (I.disjSum (Finset.univ : Finset (τ ⊕ β))).card ≤ l.length := by
    refine card_le_length_of_hit _ l Region ?_ fun a _ a' _ r => region_disjoint a a' r
    rintro (p | x | i) ha
    · obtain ⟨S, hS, hb⟩ := hI p (Finset.inl_mem_disjSum.mp ha)
      exact ⟨(.inr p.1, S), hS, rfl, hb⟩
    · exact hdep x
    · exact hfree i
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_sum] at hle
  have key : ∀ b t : ℕ, 1 ≤ b → b * (t + 1) = t * (b - 1) + (t + b) := by
    intro b t hb
    obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  calc Fintype.card β * (Fintype.card τ + 1)
      = Fintype.card τ * (Fintype.card β - 1) + (Fintype.card τ + Fintype.card β) :=
        key _ _ (by omega)
    _ ≤ I.card + (Fintype.card τ + Fintype.card β) := Nat.add_le_add_right hcard _
    _ ≤ l.length := hle
    _ = q.cost (oracle (base β τ)) := rfl

end Adversary

/-- On an alphabet of `n` letters, every algorithm that decides poset antimatroids asks
at least `⌊n / 2⌋ * (⌈n / 2⌉ - 1)` queries against some gate. -/
theorem exists_cost_ge (n : ℕ) {q : Query (Fin (n - n / 2) ⊕ Fin (n / 2)) Bool}
    (hq : Decides q) :
    ∃ (G : MonotoneGate (Fin (n - n / 2) ⊕ Fin (n / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      n / 2 * (n - n / 2 - 1) ≤ q.cost (oracle G) :=
  ⟨base _ _, inferInstance, by simpa using cost_ge_of_decides hq⟩

/-- The sharper bound in closed form. -/
theorem sharp_bound (n : ℕ) : (n - n / 2) * (n / 2 + 1) = (n + 1) ^ 2 / 4 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m = m := by omega
    rw [h1, h2, show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring]
    omega
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    rw [h1, h2, show (2 * m + 1 + 1) ^ 2 = 4 * ((m + 1) * (m + 1)) by ring]
    omega

/-- On an alphabet of `n ≥ 6` letters, every algorithm that decides poset antimatroids
asks at least `⌊(n + 1)² / 4⌋` queries against some gate. -/
theorem exists_cost_ge_sharp (n : ℕ) (hn : 6 ≤ n)
    {q : Query (Fin (n - n / 2) ⊕ Fin (n / 2)) Bool} (hq : Decides q) :
    ∃ (G : MonotoneGate (Fin (n - n / 2) ⊕ Fin (n / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      (n + 1) ^ 2 / 4 ≤ q.cost (oracle G) := by
  have h := cost_ge_of_decides_sharp hq (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, Fintype.card_fin, sharp_bound] at h
  exact ⟨base _ _, inferInstance, h⟩

/-- The alphabet of `exists_cost_ge` has `n` letters. -/
theorem card_alphabet (n : ℕ) : Fintype.card (Fin (n - n / 2) ⊕ Fin (n / 2)) = n := by
  have := Nat.div_le_self n 2
  simp
  omega

/-! ## A quadratic algorithm -/

section Combinators

variable {α : Type*} [DecidableEq α] {β : Type*}

namespace Query

omit [DecidableEq α] in
theorem cost_done (o : α → Finset α → Bool) (b : β) : cost o (done b : Query α β) = 0 := rfl

omit [DecidableEq α] in
theorem cost_ask (o : α → Finset α → Bool) (x : α) (S : Finset α) (next : Bool → Query α β) :
    cost o (ask x S next) = cost o (next (o x S)) + 1 := rfl

/-- A table of values: run `f` at every letter of the list. -/
def tabulate (f : α → Query α β) (dflt : β) : List α → Query α (α → β)
  | [] => done fun _ => dflt
  | e :: es => (f e).bind fun r => (tabulate f dflt es).bind fun t =>
      done (Function.update t e r)

theorem run_tabulate (o : α → Finset α → Bool) (f : α → Query α β) (dflt : β) :
    ∀ (es : List α) (x : α), x ∈ es → run o (tabulate f dflt es) x = run o (f x)
  | [], x, hx => absurd hx List.not_mem_nil
  | e :: es, x, hx => by
    simp only [tabulate, run_bind, run]
    by_cases hxe : x = e
    · subst hxe
      simp
    · rw [Function.update_of_ne hxe]
      exact run_tabulate o f dflt es x ((List.mem_cons.mp hx).resolve_left hxe)

theorem cost_tabulate_le (o : α → Finset α → Bool) (f : α → Query α β) (dflt : β) (B : ℕ)
    (hB : ∀ e, cost o (f e) ≤ B) : ∀ es : List α, cost o (tabulate f dflt es) ≤ es.length * B
  | [] => Nat.zero_le _
  | e :: es => by
    have ih := cost_tabulate_le o f dflt B hB es
    have he := hB e
    simp only [tabulate, cost_bind, cost_done, List.length_cons, Nat.succ_mul]
    omega

/-- The conjunction of the values at every element of the list. -/
def allOf {ι : Type*} (f : ι → Query α Bool) : List ι → Query α Bool
  | [] => done true
  | i :: is => (f i).bind fun b => (allOf f is).bind fun c => done (b && c)

omit [DecidableEq α] in
theorem run_allOf {ι : Type*} (o : α → Finset α → Bool) (f : ι → Query α Bool) :
    ∀ is : List ι, run o (allOf f is) = is.all fun i => run o (f i)
  | [] => rfl
  | i :: is => by
    simp only [allOf, run_bind, run, List.all_cons, run_allOf o f is]

omit [DecidableEq α] in
theorem cost_allOf_le {ι : Type*} (o : α → Finset α → Bool) (f : ι → Query α Bool) (B : ℕ)
    (hB : ∀ i, cost o (f i) ≤ B) : ∀ is : List ι, cost o (allOf f is) ≤ is.length * B
  | [] => Nat.zero_le _
  | i :: is => by
    have ih := cost_allOf_le o f B hB is
    have hi := hB i
    simp only [allOf, cost_bind, cost_done, List.length_cons, Nat.succ_mul]
    omega

end Query

/-- The greedy pass over a word: a letter that is not yet executed is asked at the
executed set and executed when enabled. The value is the executed word. -/
def pass : List α → List α → Query α (List α)
  | acc, [] => .done acc
  | acc, x :: W =>
    if x ∈ acc then pass acc W
    else .ask x acc.toFinset fun b => pass (if b then acc ++ [x] else acc) W

/-- No letter of the list outside `K` and `S` is enabled at `S`. -/
def quiet (K S : Finset α) : List α → Query α Bool
  | [] => .done true
  | x :: cs =>
    if x ∈ K ∨ x ∈ S then quiet K S cs
    else .ask x S fun b => if b then .done false else quiet K S cs

theorem cost_pass_le (o : α → Finset α → Bool) :
    ∀ (W acc : List α), (pass acc W).cost o ≤ W.length
  | [], _ => Nat.le_refl 0
  | x :: W, acc => by
    rw [pass]
    split
    · exact (cost_pass_le o W acc).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (cost_pass_le o W _)

theorem cost_quiet_le (o : α → Finset α → Bool) (K S : Finset α) :
    ∀ cs : List α, (quiet K S cs).cost o ≤ cs.length
  | [] => Nat.le_refl 0
  | x :: cs => by
    rw [quiet]
    split
    · exact (cost_quiet_le o K S cs).trans (Nat.le_succ _)
    · rw [Query.cost_ask, List.length_cons]
      refine Nat.succ_le_succ ?_
      cases o x S
      · exact cost_quiet_le o K S cs
      · exact Nat.zero_le _

theorem mem_pass (o : α → Finset α → Bool) :
    ∀ (W acc : List α) (x : α), x ∈ (pass acc W).run o → x ∈ acc ∨ x ∈ W
  | [], _, _, h => .inl h
  | y :: W, acc, x, h => by
    rw [pass] at h
    split at h
    · exact (mem_pass o W acc x h).imp_right (List.mem_cons_of_mem y)
    · rw [Query.run] at h
      rcases mem_pass o W _ x h with h | h
      · cases hb : o y acc.toFinset
        · rw [hb] at h
          exact .inl h
        · rw [hb] at h
          rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr (by rw [List.mem_singleton.mp h]; exact List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem y h)

theorem subset_pass (o : α → Finset α → Bool) :
    ∀ (W acc : List α) (x : α), x ∈ acc → x ∈ (pass acc W).run o
  | [], _, _, h => h
  | y :: W, acc, x, h => by
    rw [pass]
    split
    · exact subset_pass o W acc x h
    · rw [Query.run]
      refine subset_pass o W _ x ?_
      cases o y acc.toFinset
      · exact h
      · exact List.mem_append_left _ h

end Combinators

section Algorithm

variable {α : Type*} [DecidableEq α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

omit [∀ x s, Decidable (G.Enabled x s)] in
/-- A legal word has no repetition and avoids the set it starts from. -/
theorem legalFrom_nodup : ∀ (s : Finset α) (w : List α), LegalFrom G.Enabled s w →
    w.Nodup ∧ ∀ x ∈ w, x ∉ s
  | _, [], _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | s, x :: v, ⟨hx, _, hv⟩ => by
    obtain ⟨hnd, hout⟩ := legalFrom_nodup (insert x s) v hv
    refine ⟨List.nodup_cons.mpr ⟨fun hxv => hout x hxv (Finset.mem_insert_self x s), hnd⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact fun hys => hout y hy (Finset.mem_insert_of_mem hys)

/-- The pass keeps the executed word legal. -/
theorem pass_legal : ∀ (W acc : List α), Legal G.Enabled acc →
    Legal G.Enabled ((pass acc W).run (oracle G))
  | [], _, h => h
  | x :: W, acc, h => by
    rw [pass]
    split
    · exact pass_legal W acc h
    · rename_i hx
      rw [Query.run]
      refine pass_legal W _ ?_
      cases hb : oracle G x acc.toFinset
      · exact h
      · have hen : G.Enabled x acc.toFinset := of_decide_eq_true hb
        show LegalFrom G.Enabled ∅ (acc ++ [x])
        rw [legalFrom_append, Finset.union_empty]
        exact ⟨h, by simpa using hx, hen, trivial⟩

/-- The pass executes every letter of a legal subword. -/
theorem pass_complete : ∀ (W acc v : List α) (s : Finset α), v <+ W → s ⊆ acc.toFinset →
    LegalFrom G.Enabled s v → ∀ x ∈ v, x ∈ (pass acc W).run (oracle G)
  | [], acc, v, s, hv, _, _ => by
    rw [List.sublist_nil.mp hv]
    exact fun x hx => absurd hx List.not_mem_nil
  | y :: W, acc, v, s, hv, hs, hleg => by
    rw [pass]
    cases hv with
    | cons _ hv =>
      split
      · exact pass_complete W acc v s hv hs hleg
      · rw [Query.run]
        refine pass_complete W _ v s hv (hs.trans ?_) hleg
        cases oracle G y acc.toFinset
        · exact subset_rfl
        · simp
    | cons_cons _ hv =>
      rename_i v'
      obtain ⟨-, hen, hleg'⟩ := hleg
      intro x hx
      split
      · rename_i hy
        rcases List.mem_cons.mp hx with rfl | hx
        · exact subset_pass _ W acc _ hy
        · exact pass_complete W acc v' (insert y s) hv
            (Finset.insert_subset (List.mem_toFinset.mpr hy) hs) hleg' x hx
      · rw [Query.run]
        have hb : oracle G y acc.toFinset = true :=
          decide_eq_true (G.mono y s acc.toFinset hs hen)
        rw [hb]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact subset_pass _ W _ _ (by simp)
        · refine pass_complete W _ v' (insert y s) hv ?_ hleg' x hx
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · simp
          · simpa using Or.inr (List.mem_toFinset.mp (hs hz))

variable [Fintype α]

omit [Fintype α] in
/-- The fixed-point test reads the gate at every letter of the list. -/
theorem run_quiet (K S : Finset α) : ∀ cs : List α,
    (quiet K S cs).run (oracle G) = true ↔ ∀ x ∈ cs, x ∉ K → x ∉ S → ¬G.Enabled x S
  | [] => by simp [quiet, Query.run]
  | y :: cs => by
    rw [quiet]
    split
    · rename_i hy
      rw [run_quiet K S cs]
      constructor
      · intro h x hx hxK hxS
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hy (by tauto)
        · exact h x hx hxK hxS
      · exact fun h x hx => h x (List.mem_cons_of_mem y hx)
    · rename_i hy
      rw [Query.run]
      cases hb : oracle G y S
      · have hen : ¬G.Enabled y S := of_decide_eq_false hb
        simp only [Bool.false_eq_true, if_false]
        rw [run_quiet K S cs]
        constructor
        · intro h x hx hxK hxS
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hen
          · exact h x hx hxK hxS
        · exact fun h x hx => h x (List.mem_cons_of_mem y hx)
      · have hen : G.Enabled y S := of_decide_eq_true hb
        simp only [if_true, Query.run, Bool.false_eq_true, false_iff]
        exact fun h => h y List.mem_cons_self (fun hK => hy (.inl hK)) (fun hS => hy (.inr hS)) hen

/-- The saturation avoiding `e`, by one pass over a legal word of the live letters,
with the test that the result is a fixed point. -/
def satPass (elems w : List α) (e : α) : Query α (Finset α × Bool) :=
  (pass [] (w.filter fun x => decide (x ≠ e))).bind fun r =>
    (quiet {e} r.toFinset elems).bind fun ok => .done (r.toFinset, ok)

/-- The needs-set of `d` read off a table of saturations. -/
def needsOf (elems : List α) (t : α → Finset α × Bool) (d : α) : Finset α :=
  elems.toFinset.filter fun e => d ∉ (t e).1

/-- The needs-set of `d` is executed by one pass over the legal word. -/
def needsPass (elems w : List α) (t : α → Finset α × Bool) (d : α) : Query α Bool :=
  (pass [] (w.filter fun x => decide (x ∈ needsOf elems t d))).bind fun r =>
    .done (decide (needsOf elems t d ⊆ r.toFinset))

/-- The quadratic test: saturate once by sweeps and keep the legal word; for each letter
one pass and one fixed-point test; for each live letter one pass over its needs-set. -/
def recognize (elems : List α) : Query α Bool :=
  (pass [] (List.replicate elems.length elems).flatten).bind fun w =>
    (Query.tabulate (satPass elems w) (∅, false) elems).bind fun t =>
      (Query.allOf (needsPass elems w t) w).bind fun ok =>
        .done ((elems.all fun e => (t e).2) && ok)

omit [DecidableEq α] [Fintype α] in
theorem sublist_flatten_replicate (elems : List α) :
    ∀ (v : List α) (k : ℕ), v.length ≤ k → (∀ x ∈ v, x ∈ elems) →
      v <+ (List.replicate k elems).flatten
  | [], _, _, _ => List.nil_sublist _
  | x :: v, 0, h, _ => absurd h (by simp)
  | x :: v, k + 1, h, hmem => by
    rw [List.replicate_succ, List.flatten_cons]
    have h1 : [x] <+ elems := List.singleton_sublist.mpr (hmem x List.mem_cons_self)
    exact h1.append (sublist_flatten_replicate elems v k (by simpa using h)
      fun y hy => hmem y (List.mem_cons_of_mem x hy))

omit [DecidableEq α] [Fintype α] in
theorem filter_sublist_filter (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, l.filter p <+ l.filter q
  | [] => List.Sublist.slnil
  | x :: l => by
    have ih := filter_sublist_filter p q hpq l
    cases hp : p x with
    | true =>
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (hpq x hp)]
      exact ih.cons_cons x
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      cases hq : q x with
      | true =>
        rw [List.filter_cons_of_pos hq]
        exact ih.cons x
      | false =>
        rw [List.filter_cons_of_neg (by simp [hq])]
        exact ih

section Correct

variable {elems : List α} (hall : ∀ x, x ∈ elems)

include hall

/-- The sweeps return a legal word of the live letters. -/
theorem sweep_spec :
    Legal G.Enabled ((pass [] (List.replicate elems.length elems).flatten).run (oracle G)) ∧
      ((pass [] (List.replicate elems.length elems).flatten).run (oracle G)).toFinset =
        sat G ∅ := by
  have hleg := pass_legal G (List.replicate elems.length elems).flatten [] trivial
  refine ⟨hleg, le_antisymm ?_ ?_⟩
  · have hr := reachable_of_legalFrom Reachable.empty hleg
    rw [Finset.union_empty] at hr
    exact subset_sat G ∅ hr (Finset.disjoint_empty_right _)
  · obtain ⟨v, hv, hvset⟩ := exists_legal_of_reachable (sat_reachable G ∅)
    have hlen : v.length ≤ elems.length :=
      ((legalFrom_nodup G ∅ v hv).1.subperm fun x _ => hall x).length_le
    have hsub := sublist_flatten_replicate elems v elems.length hlen fun x _ => hall x
    intro x hx
    rw [← hvset] at hx
    exact List.mem_toFinset.mpr
      (pass_complete G _ [] v ∅ hsub (Finset.empty_subset _) hv x (List.mem_toFinset.mp hx))

omit hall in
/-- One pass over a legal word of the live letters, without `e`: the result is
reachable and avoids `e`, so it lies inside the saturation avoiding `e`. -/
theorem satPass_subset (w : List α) (e : α) :
    ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset ⊆ sat G {e} := by
  have hleg := pass_legal G (w.filter fun x => decide (x ≠ e)) [] trivial
  have hr := reachable_of_legalFrom Reachable.empty hleg
  rw [Finset.union_empty] at hr
  refine subset_sat G {e} hr (Finset.disjoint_singleton_right.mpr fun he => ?_)
  rcases mem_pass _ _ _ _ (List.mem_toFinset.mp he) with h | h
  · exact absurd h List.not_mem_nil
  · simpa using (List.mem_filter.mp h).2

/-- When the fixed-point test passes, the pass has returned the saturation. -/
theorem satPass_eq_of_quiet (w : List α) (e : α)
    (hq : (quiet {e} ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset
      elems).run (oracle G) = true) :
    ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset = sat G {e} := by
  refine le_antisymm (satPass_subset G w e) ?_
  rw [run_quiet] at hq
  refine subset_of_fixed G ?_ _ (sat_reachable G {e}) (sat_disjoint G {e})
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨-, hxK, hxS, hen⟩ := Finset.mem_filter.mp hx
  exact hq x (hall x) hxK hxS hen

/-- The algorithm decides poset antimatroids. -/
theorem recognize_decides : Decides (recognize elems) := by
  intro G _
  obtain ⟨hwleg, hwset⟩ := sweep_spec G hall
  set w := (pass [] (List.replicate elems.length elems).flatten).run (oracle G) with hw
  set t := (Query.tabulate (satPass elems w) (∅, false) elems).run (oracle G) with ht
  have hrun : (recognize elems).run (oracle G) =
      ((elems.all fun e => (t e).2) &&
        w.all fun d => (needsPass elems w t d).run (oracle G)) := by
    simp only [recognize, Query.run_bind, Query.run, Query.run_allOf, ← hw, ← ht]
  have hte : ∀ e, t e = (((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset,
      (quiet {e} ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset
        elems).run (oracle G)) := by
    intro e
    rw [ht, Query.run_tabulate _ _ _ _ _ (hall e)]
    simp only [satPass, Query.run_bind, Query.run]
  have helems : elems.toFinset = Finset.univ := by
    ext x
    simp [hall x]
  -- When every fixed-point test passes, the table holds the saturations.
  have hneeds : (∀ e, (t e).2 = true) → ∀ d, needsOf elems t d = needs G d := by
    intro hok d
    have h1 : ∀ e, (t e).1 = sat G {e} := fun e => by
      have := hok e
      rw [hte e] at this ⊢
      exact satPass_eq_of_quiet G hall w e this
    rw [needsOf, needs, helems]
    exact Finset.filter_congr fun e _ => by rw [h1 e]
  have hpass : ∀ d, (needsPass elems w t d).run (oracle G) = true ↔
      needsOf elems t d ⊆ ((pass [] (w.filter fun x => decide (x ∈ needsOf elems t d))).run
        (oracle G)).toFinset := by
    intro d
    simp only [needsPass, Query.run_bind, Query.run, decide_eq_true_iff]
  rw [hrun, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    ← posetCheck_iff_interClosed, posetCheck_eq_true_iff]
  constructor
  · rintro ⟨hok, hnp⟩ d hd
    have hok' : ∀ e, (t e).2 = true := fun e => hok e (hall e)
    have hdw : d ∈ w := by
      rw [← List.mem_toFinset, hwset]
      exact (live_iff_mem_sat G d).mp hd
    have hsub := (hpass d).mp (hnp d hdw)
    rw [hneeds hok' d] at hsub
    have hleg := pass_legal G (w.filter fun x => decide (x ∈ needs G d)) [] trivial
    have hr := reachable_of_legalFrom Reachable.empty hleg
    rw [Finset.union_empty] at hr
    have heq : ((pass [] (w.filter fun x => decide (x ∈ needs G d))).run (oracle G)).toFinset =
        needs G d := by
      refine le_antisymm (fun x hx => ?_) hsub
      rcases mem_pass _ _ _ _ (List.mem_toFinset.mp hx) with h | h
      · exact absurd h List.not_mem_nil
      · simpa using (List.mem_filter.mp h).2
    rwa [heq] at hr
  · intro hposet
    have hi : InterClosed (family (monotone_locallyPersistent G)) :=
      (posetCheck_iff_interClosed G).mp ((posetCheck_eq_true_iff G).mpr hposet)
    have hp : ∀ x, Live G.Enabled x → PrincipalEffectiveGuard G.Enabled x := fun x hx =>
      principal_of_interClosed G hi hx
    have hok : ∀ e, (t e).2 = true := by
      intro e
      rw [hte e]
      have hfil := legal_filter_of_principal G hp (sat_reachable G {e}) w hwleg
      have hsub : (w.filter fun x => decide (x ∈ sat G {e})) <+
          w.filter fun x => decide (x ≠ e) :=
        filter_sublist_filter _ _ (fun x hx => by
          have hx' : x ∈ sat G {e} := of_decide_eq_true hx
          exact decide_eq_true fun hxe =>
            Finset.disjoint_left.mp (sat_disjoint G {e}) hx' (by simp [hxe])) w
      have heq : ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset =
          sat G {e} := by
        refine le_antisymm (satPass_subset G w e) fun x hx => ?_
        have hxw : x ∈ w := by
          rw [← List.mem_toFinset, hwset]
          exact subset_sat G ∅ (sat_reachable G {e}) (Finset.disjoint_empty_right _) hx
        exact List.mem_toFinset.mpr (pass_complete G _ [] _ ∅ hsub (Finset.empty_subset _) hfil x
          (List.mem_filter.mpr ⟨hxw, decide_eq_true hx⟩))
      show (quiet {e} ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset
        elems).run (oracle G) = true
      rw [heq, run_quiet]
      intro x _ hxK hxS hen
      have hfix : enabledFresh G {e} (sat G {e}) = ∅ := saturate_fixed G {e} _ ∅ (by simp)
      have : x ∈ enabledFresh G {e} (sat G {e}) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxK, hxS, hen⟩
      rw [hfix] at this
      exact Finset.notMem_empty x this
    refine ⟨fun e _ => hok e, fun d hdw => ?_⟩
    rw [hpass d, hneeds hok d]
    have hlive : Live G.Enabled d := by
      rw [live_iff_mem_sat, ← hwset]
      exact List.mem_toFinset.mpr hdw
    have hreach := hposet d hlive
    have hfil := legal_filter_of_principal G hp hreach w hwleg
    intro x hx
    have hxw : x ∈ w := by
      rw [← List.mem_toFinset, hwset]
      exact subset_sat G ∅ hreach (Finset.disjoint_empty_right _) hx
    exact List.mem_toFinset.mpr (pass_complete G _ [] _ ∅ (List.Sublist.refl _)
      (Finset.empty_subset _) hfil x (List.mem_filter.mpr ⟨hxw, decide_eq_true hx⟩))

/-- The algorithm asks at most `4 n²` queries, for a list of `n` letters. -/
theorem cost_recognize_le :
    (recognize elems).cost (oracle G) ≤ 4 * (elems.length * elems.length) := by
  obtain ⟨hwleg, -⟩ := sweep_spec G hall
  set w := (pass [] (List.replicate elems.length elems).flatten).run (oracle G) with hw
  have hwlen : w.length ≤ elems.length :=
    ((legalFrom_nodup G ∅ w hwleg).1.subperm fun x _ => hall x).length_le
  have hfilter : ∀ p : α → Bool, (w.filter p).length ≤ elems.length := fun p =>
    (List.length_filter_le p w).trans hwlen
  have h1 : (pass [] (List.replicate elems.length elems).flatten).cost (oracle G) ≤
      elems.length * elems.length := by
    refine (cost_pass_le _ _ _).trans ?_
    simp
  have hsat : ∀ e, (satPass elems w e).cost (oracle G) ≤ 2 * elems.length := by
    intro e
    simp only [satPass, Query.cost_bind, Query.cost_done]
    have ha := (cost_pass_le (oracle G) (w.filter fun x => decide (x ≠ e)) []).trans (hfilter _)
    have hb := cost_quiet_le (oracle G) {e}
      ((pass [] (w.filter fun x => decide (x ≠ e))).run (oracle G)).toFinset elems
    omega
  have htab := Query.cost_tabulate_le (oracle G) (satPass elems w) (∅, false)
    (2 * elems.length) hsat elems
  have hneed : ∀ (t : α → Finset α × Bool) (d : α),
      (needsPass elems w t d).cost (oracle G) ≤ elems.length := by
    intro t d
    simp only [needsPass, Query.cost_bind, Query.cost_done]
    exact (cost_pass_le (oracle G) _ []).trans (hfilter _)
  have hall' : ∀ t : α → Finset α × Bool,
      (Query.allOf (needsPass elems w t) w).cost (oracle G) ≤ elems.length * elems.length :=
    fun t => (Query.cost_allOf_le (oracle G) _ elems.length (hneed t) w).trans
      (Nat.mul_le_mul_right _ hwlen)
  simp only [recognize, Query.cost_bind, Query.cost_done, ← hw]
  have h3 := hall' ((Query.tabulate (satPass elems w) (∅, false) elems).run (oracle G))
  have h4 : elems.length * (2 * elems.length) = 2 * (elems.length * elems.length) := by ring
  omega

end Correct

end Algorithm

/-- On `Fin n` the quadratic test decides poset antimatroids with at most `4 n²`
queries against every gate. -/
theorem exists_quadratic (n : ℕ) :
    ∃ q : Query (Fin n) Bool, Decides q ∧
      ∀ (G : MonotoneGate (Fin n)) [∀ x s, Decidable (G.Enabled x s)],
        q.cost (oracle G) ≤ 4 * (n * n) := by
  refine ⟨recognize (List.finRange n), recognize_decides (fun x => List.mem_finRange x),
    fun G _ => ?_⟩
  have := cost_recognize_le G (elems := List.finRange n) fun x => List.mem_finRange x
  simpa using this

/-! ## Certified algorithms -/

section Certified

variable {α : Type*} [DecidableEq α] {β : Type*}

/-- The least monotone gate with the given positive answers: a letter is enabled at a set
that contains the set of one of its positive pairs. -/
def leastGate (pos : List (α × Finset α)) : MonotoneGate α where
  Enabled x S := ∃ T, (x, T) ∈ pos ∧ T ⊆ S
  mono := fun _ _ _ hst ⟨T, hT, hTs⟩ => ⟨T, hT, hTs.trans hst⟩

/-- **Certified algorithms.** Against the oracle `o`, from the positive answers `pos`, the
algorithm asks only at sets that the positive answers received so far show reachable: each
asked set is reachable for the least gate of those answers. -/
def Certified (o : α → Finset α → Bool) : List (α × Finset α) → Query α β → Prop
  | _, .done _ => True
  | pos, .ask x S next => Reachable (leastGate pos).Enabled S ∧
      Certified o (if o x S then (x, S) :: pos else pos) (next (o x S))

end Certified

/-! ## The hidden chain

The adversary against certified algorithms hides a chain. The chain gate of a word enables
each letter of the word after the letters before it; its reachable sets are the sets of the
prefixes, so it is a poset antimatroid. The fork after a word lets two letters `u` and `v`
follow the word and a third letter `t` follow the word with `u` or with `v`; it is not. -/

section HiddenChain

variable {α : Type*} [DecidableEq α]

/-- The chain gate of a word: a letter is enabled at a set that contains the letters before
one of its occurrences in the word. -/
def wordGate (w : List α) : MonotoneGate α where
  Enabled x S := ∃ p, p ++ [x] <+: w ∧ p.toFinset ⊆ S
  mono := fun _ _ _ hst ⟨p, hp, hpS⟩ => ⟨p, hp, hpS.trans hst⟩

/-- A letter enabled by the chain gate of a word is a letter of the word. -/
theorem mem_of_wordGate {w : List α} {x : α} {S : Finset α}
    (h : (wordGate w).Enabled x S) : x ∈ w := by
  obtain ⟨p, hp, -⟩ := h
  exact hp.subset (List.mem_append_right p (List.mem_singleton_self x))

/-- The chain gate of a word with one more letter: the gate of the word, or the new letter at
a set that contains the whole word. -/
theorem wordGate_append_iff {w : List α} {x y : α} {S : Finset α} :
    (wordGate (w ++ [x])).Enabled y S ↔
      (wordGate w).Enabled y S ∨ (y = x ∧ w.toFinset ⊆ S) := by
  constructor
  · rintro ⟨p, hp, hpS⟩
    rcases List.prefix_concat_iff.mp hp with h | h
    · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp h
      exact .inr ⟨rfl, hpS⟩
    · exact .inl ⟨p, h, hpS⟩
  · rintro (⟨p, hp, hpS⟩ | ⟨rfl, hS⟩)
    · exact ⟨p, hp.trans (List.prefix_append w [x]), hpS⟩
    · exact ⟨w, List.prefix_refl _, hS⟩

/-- Reachability grows with the gate: a set reachable for a gate is reachable for every gate
that enables at least as much. -/
theorem reachable_of_imp {E E' : α → Finset α → Prop} (h : ∀ x S, E x S → E' x S)
    {S : Finset α} (hS : Reachable E S) : Reachable E' S := by
  induction hS with
  | empty => exact Reachable.empty
  | insert _ hx hen ih => exact Reachable.insert ih hx (h _ _ hen)

/-- The set of a word with one more letter is the set of the word with that letter. -/
theorem toFinset_append_singleton (w : List α) (x : α) :
    (w ++ [x]).toFinset = insert x w.toFinset := by
  rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_insert,
    Finset.union_empty]

/-- The chain gate of a word reaches the set of the word. -/
theorem reachable_wordGate (w : List α) : Reachable (wordGate w).Enabled w.toFinset := by
  induction w using List.reverseRecOn with
  | nil => exact Reachable.empty
  | append_singleton w x ih =>
    have h := reachable_of_imp (E' := (wordGate (w ++ [x])).Enabled)
      (fun y S hy => wordGate_append_iff.mpr (.inl hy)) ih
    rw [toFinset_append_singleton]
    by_cases hx : x ∈ w.toFinset
    · rwa [Finset.insert_eq_of_mem hx]
    · exact Reachable.insert h hx (wordGate_append_iff.mpr (.inr ⟨rfl, subset_rfl⟩))

/-- The reachable sets of the chain gate of a word are sets of prefixes of the word. -/
theorem exists_prefix_of_reachable_wordGate {w : List α} {S : Finset α}
    (hS : Reachable (wordGate w).Enabled S) : ∃ p, p <+: w ∧ S = p.toFinset := by
  induction hS with
  | empty => exact ⟨[], List.nil_prefix, rfl⟩
  | @insert S y _ hy hen ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    obtain ⟨p', hp', hp'S⟩ := hen
    refine ⟨p' ++ [y], hp', ?_⟩
    rw [toFinset_append_singleton]
    rcases List.prefix_or_prefix_of_prefix hp hp' with h | h
    · refine Finset.Subset.antisymm (Finset.insert_subset (Finset.mem_insert_self y _) ?_)
        (Finset.insert_subset_insert y hp'S)
      intro z hz
      have hz' : z ∈ p' ++ [y] := h.subset (List.mem_toFinset.mp hz)
      rw [← toFinset_append_singleton]
      exact List.mem_toFinset.mpr hz'
    · exact absurd (List.mem_toFinset.mpr (h.subset (List.mem_append_right p'
        (List.mem_singleton_self y)))) hy

/-- The chain gate of a word is a poset antimatroid: its reachable sets are nested. -/
theorem interClosed_wordGate (w : List α) :
    InterClosed (family (monotone_locallyPersistent (wordGate w))) := by
  intro A B hA hB
  obtain ⟨p, hp, rfl⟩ := exists_prefix_of_reachable_wordGate hA
  obtain ⟨p', hp', rfl⟩ := exists_prefix_of_reachable_wordGate hB
  rcases List.prefix_or_prefix_of_prefix hp hp' with h | h
  · rw [Finset.inter_eq_left.mpr fun z hz =>
      List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hz))]
    exact hA
  · rw [Finset.inter_eq_right.mpr fun z hz =>
      List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hz))]
    exact hB

/-- The fork after a word: the letters of the word as in its chain, `u` and `v` at a set that
contains the whole word, and `t` at a set that contains the whole word and `u` or `v`. -/
def forkGate (w : List α) (u v t : α) : MonotoneGate α where
  Enabled x S := (wordGate w).Enabled x S ∨ ((x = u ∨ x = v) ∧ w.toFinset ⊆ S) ∨
    (x = t ∧ w.toFinset ⊆ S ∧ (u ∈ S ∨ v ∈ S))
  mono := fun x _ _ hst h => h.imp ((wordGate w).mono x _ _ hst) fun h =>
    h.imp (fun h => ⟨h.1, h.2.trans hst⟩) fun h =>
      ⟨h.1, h.2.1.trans hst, h.2.2.imp (fun h => hst h) fun h => hst h⟩

/-- The fork is not a poset antimatroid: `t` is reachable after the word with `u` and after
the word with `v`, and not after the word alone. -/
theorem not_interClosed_forkGate {w : List α} {u v t : α} (hu : u ∉ w) (hv : v ∉ w)
    (ht : t ∉ w) (huv : u ≠ v) (htu : t ≠ u) (htv : t ≠ v) :
    ¬InterClosed (family (monotone_locallyPersistent (forkGate w u v t))) := by
  intro hi
  have hinv : ∀ S, Reachable (forkGate w u v t).Enabled S → t ∈ S →
      u ∈ S ∨ v ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rcases hen with h | h | h
        · exact absurd (mem_of_wordGate h) ht
        · rcases h.1 with h | h
          · exact absurd h htu
          · exact absurd h htv
        · exact h.2.2.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
      · exact (ih hz).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  have hW : Reachable (forkGate w u v t).Enabled w.toFinset :=
    reachable_of_imp (fun _ _ h => Or.inl h) (reachable_wordGate w)
  have hside : ∀ m, (m = u ∨ m = v) →
      Reachable (forkGate w u v t).Enabled (insert t (insert m w.toFinset)) := by
    intro m hm
    have hmw : m ∉ w.toFinset := by
      rcases hm with rfl | rfl
      · exact fun h => hu (List.mem_toFinset.mp h)
      · exact fun h => hv (List.mem_toFinset.mp h)
    have h1 := Reachable.insert hW hmw (Or.inr (Or.inl ⟨hm, subset_rfl⟩))
    have htm : t ∉ insert m w.toFinset := by
      rw [Finset.mem_insert, not_or]
      refine ⟨?_, fun h => ht (List.mem_toFinset.mp h)⟩
      rcases hm with rfl | rfl
      · exact htu
      · exact htv
    refine Reachable.insert h1 htm (Or.inr (Or.inr ⟨rfl, Finset.subset_insert _ _, ?_⟩))
    rcases hm with rfl | rfl
    · exact .inl (Finset.mem_insert_self _ _)
    · exact .inr (Finset.mem_insert_self _ _)
  have hinter := hi _ _ (hside u (.inl rfl)) (hside v (.inr rfl))
  rcases hinv _ hinter
    (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩) with h | h
  · simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset] at h
    rcases h.2 with h | h | h
    · exact htu h.symm
    · exact huv h
    · exact hu h
  · simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset] at h
    rcases h.1 with h | h | h
    · exact htv h.symm
    · exact huv h.symm
    · exact hv h

end HiddenChain

/-! ## The adversary against certified algorithms

A stage of the adversary is a word `w` of placed letters and a set `C` of candidates for the
next letter. A gate extends the stage when it agrees with the chain gate of `w` at every
prefix of `w`, except about the candidates at the whole of `w`. Against a certified algorithm
every positive answer is given by the chain gate of `w`, so every asked set is the set of a
prefix of `w` (`reachable_wordGate_of_leastGate`). At the whole word the adversary refuses
each candidate while another remains and accepts the last one; elsewhere it answers as the
chain (`exists_answer`). While the bound of the stage is positive, the chain gate and a fork
both extend the stage (`exists_fork`), so a deciding algorithm cannot stop. -/

section CertifiedAdversary

variable {α : Type*} [DecidableEq α]

/-- The gate agrees with the chain gate of `w` at every prefix of `w`, except about the letters
of `C` at the whole of `w`. -/
def ExtendsStage (G : MonotoneGate α) (w : List α) (C : Finset α) : Prop :=
  ∀ p, p <+: w → ∀ x, (p = w → x ∉ C) →
    (G.Enabled x p.toFinset ↔ (wordGate w).Enabled x p.toFinset)

/-- The chain gate of a word extends every stage on that word. -/
theorem extendsStage_wordGate (w : List α) (C : Finset α) : ExtendsStage (wordGate w) w C :=
  fun _ _ _ _ => Iff.rfl

/-- A gate that extends a stage extends the stage on the same word with more candidates. -/
theorem extendsStage_of_subset {G : MonotoneGate α} {w : List α} {C C' : Finset α}
    (hC : C' ⊆ C) (h : ExtendsStage G w C') : ExtendsStage G w C :=
  fun p hp x hx => h p hp x fun hpw hxC => hx hpw (hC hxC)

omit [DecidableEq α] in
/-- A word without repetition, with one more letter outside it, has no repetition. -/
theorem nodup_append_singleton {w : List α} {x : α} (hw : w.Nodup) (hx : x ∉ w) :
    (w ++ [x]).Nodup :=
  List.nodup_append.mpr ⟨hw, List.nodup_singleton x, fun a ha b hb hab => hx (by
    rw [List.mem_singleton] at hb
    rw [← hb, ← hab]
    exact ha)⟩

/-- A prefix of a word without repetition that contains every letter of the word is the
word. -/
theorem eq_of_isPrefix_of_subset {p w : List α} (hw : w.Nodup) (hp : p <+: w)
    (hsub : w.toFinset ⊆ p.toFinset) : p = w := by
  refine hp.eq_of_length (le_antisymm hp.length_le ?_)
  calc w.length = w.toFinset.card := (List.toFinset_card_of_nodup hw).symm
    _ ≤ p.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.length := List.toFinset_card_le p

/-- A gate that extends the stage after the candidate `x` is placed extends the stage
before. -/
theorem extendsStage_of_append {G : MonotoneGate α} {w : List α} {x : α} {C C' : Finset α}
    (hw : w.Nodup) (hx : x ∈ C) (h : ExtendsStage G (w ++ [x]) C') : ExtendsStage G w C := by
  intro p hp y hy
  have hp' : p <+: w ++ [x] := hp.trans (List.prefix_append w [x])
  have hne : p ≠ w ++ [x] := fun h' => by
    have := hp.length_le
    rw [h', List.length_append, List.length_singleton] at this
    omega
  rw [h p hp' y fun h' => absurd h' hne, wordGate_append_iff]
  refine or_iff_left fun ⟨hyx, hsub⟩ => ?_
  exact hy (eq_of_isPrefix_of_subset hw hp hsub) (hyx ▸ hx)

/-- The fork after a word extends the stage on that word with candidates `u` and `v`. -/
theorem extendsStage_forkGate {w : List α} {u v t : α} (hw : w.Nodup) (hu : u ∉ w)
    (hv : v ∉ w) : ExtendsStage (forkGate w u v t) w {u, v} := by
  intro p hp y hy
  refine or_iff_left ?_
  rintro (⟨hyuv, hsub⟩ | ⟨-, hsub, huv⟩)
  · refine hy (eq_of_isPrefix_of_subset hw hp hsub) ?_
    rcases hyuv with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · obtain rfl := eq_of_isPrefix_of_subset hw hp hsub
    rcases huv with h | h
    · exact hu (List.mem_toFinset.mp h)
    · exact hv (List.mem_toFinset.mp h)

/-- When every positive answer is given by the chain gate of `w`, the sets reachable for the
least gate of the answers are reachable for the chain gate. -/
theorem reachable_wordGate_of_leastGate {w : List α} {pos : List (α × Finset α)}
    (hpos : ∀ e ∈ pos, (wordGate w).Enabled e.1 e.2) {S : Finset α}
    (hS : Reachable (leastGate pos).Enabled S) : Reachable (wordGate w).Enabled S :=
  reachable_of_imp (fun x S ⟨T, hT, hTS⟩ => (wordGate w).mono x T S hTS (hpos _ hT)) hS

variable [Fintype α]

/-- A stage of the adversary: a word without repetition, candidates outside it, a candidate
while a letter is unplaced, and positive answers all given by the chain gate of the word. -/
def IsStage (w : List α) (C : Finset α) (pos : List (α × Finset α)) : Prop :=
  w.Nodup ∧ (∀ y ∈ C, y ∉ w) ∧ (w.length < Fintype.card α → C.Nonempty) ∧
    ∀ e ∈ pos, (wordGate w).Enabled e.1 e.2

/-- The number of queries that the adversary still forces at a stage: the candidates, plus
`r (r - 1) / 2`, less four, where `r` letters are unplaced. -/
def stageBound (w : List α) (C : Finset α) : ℕ :=
  C.card + (Fintype.card α - w.length) * (Fintype.card α - w.length - 1) / 2 - 4

/-- **The adversary's answer.** At a stage, a query at the set of a prefix of the word gets an
answer and a next stage: every gate that extends the next stage extends the stage and gives
that answer, and the bound drops by at most one. -/
theorem exists_answer {w : List α} {C : Finset α} {pos : List (α × Finset α)}
    (h : IsStage w C pos) (x : α) {p : List α} (hp : p <+: w) :
    ∃ (b : Bool) (w' : List α) (C' : Finset α),
      IsStage w' C' (if b then (x, p.toFinset) :: pos else pos) ∧
      (∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], ExtendsStage G w' C' →
        ExtendsStage G w C ∧ oracle G x p.toFinset = b) ∧
      stageBound w C ≤ stageBound w' C' + 1 := by
  classical
  obtain ⟨hw, hC, hne, hpos⟩ := h
  by_cases hA : p = w ∧ x ∈ C
  · obtain ⟨rfl, hxC⟩ := hA
    have hxp : x ∉ p := hC x hxC
    by_cases hB : ∃ y ∈ C, y ≠ x
    · -- Another candidate remains: refuse `x`.
      refine ⟨false, p, C.erase x, ⟨hw, fun y hy => hC y (Finset.mem_of_mem_erase hy),
        fun _ => ?_, fun e he => hpos e (by rwa [if_neg Bool.false_ne_true] at he)⟩,
        fun G _ hG => ?_, ?_⟩
      · obtain ⟨y, hy, hyx⟩ := hB
        exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩
      · refine ⟨extendsStage_of_subset (Finset.erase_subset x C) hG, ?_⟩
        have hiff := hG p (List.prefix_refl p) x fun _ => Finset.notMem_erase x C
        exact decide_eq_false fun hen => hxp (mem_of_wordGate (hiff.mp hen))
      · have h1 := Finset.card_erase_of_mem hxC
        have h2 := Finset.card_pos.mpr ⟨x, hxC⟩
        simp only [stageBound]
        omega
    · -- `x` is the last candidate: accept it and place it.
      have hB : ∀ y ∈ C, y = x := fun y hy =>
        Classical.byContradiction fun hyx => hB ⟨y, hy, hyx⟩
      have hp' : (p ++ [x]).Nodup := nodup_append_singleton hw hxp
      have hcard : (p ++ [x]).toFinset.card = p.length + 1 := by
        rw [List.toFinset_card_of_nodup hp', List.length_append, List.length_singleton]
      have hle : p.length + 1 ≤ Fintype.card α := hcard ▸ Finset.card_le_univ _
      refine ⟨true, p ++ [x], Finset.univ \ (p ++ [x]).toFinset,
        ⟨hp', fun y hy hyp => ?_, fun hlt => ?_, ?_⟩, fun G _ hG => ?_, ?_⟩
      · exact (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hyp)
      · rw [← Finset.card_pos, Finset.card_univ_sdiff, hcard]
        rw [List.length_append, List.length_singleton] at hlt
        omega
      · intro e he
        rw [if_pos rfl, List.mem_cons] at he
        rcases he with rfl | he
        · exact wordGate_append_iff.mpr (.inr ⟨rfl, subset_rfl⟩)
        · exact wordGate_append_iff.mpr (.inl (hpos e he))
      · refine ⟨extendsStage_of_append hw hxC hG, ?_⟩
        have hne' : p ≠ p ++ [x] := fun h' => by
          have := congrArg List.length h'
          rw [List.length_append, List.length_singleton] at this
          omega
        have hiff := hG p (List.prefix_append p [x]) x fun h' => absurd h' hne'
        exact decide_eq_true (hiff.mpr (wordGate_append_iff.mpr (.inr ⟨rfl, subset_rfl⟩)))
      · have hC1 : C.card = 1 :=
          Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hxC, hB⟩⟩
        simp only [stageBound]
        rw [hC1, Finset.card_univ_sdiff, hcard, List.length_append, List.length_singleton]
        obtain ⟨m, hm⟩ : ∃ m, Fintype.card α - p.length = m + 1 :=
          ⟨Fintype.card α - p.length - 1, by omega⟩
        have hm' : Fintype.card α - (p.length + 1) = m := by omega
        rw [hm, hm', Nat.triangle_succ]
        omega
  · -- Any other query: the answer of the chain.
    refine ⟨decide ((wordGate w).Enabled x p.toFinset), w, C, ⟨hw, hC, hne, ?_⟩,
      fun G _ hG => ⟨hG, decide_eq_decide.mpr (hG p hp x fun hpw hxC => hA ⟨hpw, hxC⟩)⟩,
      by omega⟩
    intro e he
    by_cases hen : (wordGate w).Enabled x p.toFinset
    · rw [if_pos (decide_eq_true hen), List.mem_cons] at he
      rcases he with rfl | he
      · exact hen
      · exact hpos e he
    · rw [if_neg fun h => hen (of_decide_eq_true h)] at he
      exact hpos e he

/-- **The fork survives.** At a stage with a positive bound, some gate that extends the stage
is not a poset antimatroid: a fork on two candidates, or the last candidate placed and then a
fork on three further letters. -/
theorem exists_fork {w : List α} {C : Finset α} {pos : List (α × Finset α)}
    (h : IsStage w C pos) (hb : 0 < stageBound w C) :
    ∃ G : MonotoneGate α, ExtendsStage G w C ∧
      ¬InterClosed (family (monotone_locallyPersistent G)) := by
  obtain ⟨hw, hC, hne, -⟩ := h
  have hR : (Finset.univ \ w.toFinset).card = Fintype.card α - w.length := by
    rw [Finset.card_univ_sdiff, List.toFinset_card_of_nodup hw]
  have hCR : C ⊆ Finset.univ \ w.toFinset := fun y hy =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hC y hy (List.mem_toFinset.mp h)⟩
  have hcard : C.card ≤ Fintype.card α - w.length := hR ▸ Finset.card_le_card hCR
  unfold stageBound at hb
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card α - w.length = r := ⟨_, rfl⟩
  rw [hr] at hb hcard hR
  rcases Nat.lt_or_ge 1 C.card with h2 | h1
  · -- Two candidates: a fork on them.
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have : r * (r - 1) ≤ 2 * 1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hu' := hC u hu
    have hv' := hC v hv
    have hpos3 : 0 < ((Finset.univ \ w.toFinset) \ {u, v}).card := by
      have h3 := Finset.le_card_sdiff {u, v} (Finset.univ \ w.toFinset)
      have h4 : ({u, v} : Finset α).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos3
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_toFinset,
      Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    refine ⟨forkGate w u v t, extendsStage_of_subset ?_ (extendsStage_forkGate hw hu' hv'),
      not_interClosed_forkGate hu' hv' ht.1 huv ht.2.1 ht.2.2⟩
    exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  · -- One candidate: place it, then a fork on three further letters.
    have hc1 : C.card = 1 := by
      rcases Nat.eq_zero_or_pos C.card with h0 | h0
      · have hCe : ¬C.Nonempty := by
          rw [← Finset.card_pos]
          omega
        have hr0 : r = 0 := by
          by_contra hr0
          exact hCe (hne (by omega))
        subst hr0
        omega
      · omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
    have hr4 : 4 ≤ r := by
      by_contra hlt
      have : r * (r - 1) ≤ 3 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hxw : x ∉ w := hC x (Finset.mem_singleton_self x)
    have hw' : (w ++ [x]).Nodup := nodup_append_singleton hw hxw
    have hR' : 2 < (Finset.univ \ (w ++ [x]).toFinset).card := by
      rw [Finset.card_univ_sdiff, List.toFinset_card_of_nodup hw', List.length_append,
        List.length_singleton]
      omega
    obtain ⟨a, b, t, ha, hb', ht, hab, hat, hbt⟩ := Finset.two_lt_card_iff.mp hR'
    have hout : ∀ y ∈ Finset.univ \ (w ++ [x]).toFinset, y ∉ w ++ [x] := fun y hy h =>
      (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr h)
    exact ⟨forkGate (w ++ [x]) a b t,
      extendsStage_of_append hw (Finset.mem_singleton_self x)
        (extendsStage_forkGate hw' (hout a ha) (hout b hb')),
      not_interClosed_forkGate (hout a ha) (hout b hb') (hout t ht) hab hat.symm hbt.symm⟩

/-- **The adversary bound.** From a stage, an algorithm that is certified on every poset
antimatroid that extends the stage, and decides on every gate that extends it, asks at least
the bound of the stage against some gate that extends it. -/
theorem cost_ge_stageBound (q : Query α Bool) : ∀ {w : List α} {C : Finset α}
    {pos : List (α × Finset α)}, IsStage w C pos →
    (∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], ExtendsStage G w C →
      InterClosed (family (monotone_locallyPersistent G)) → Certified (oracle G) pos q) →
    (∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], ExtendsStage G w C →
      (q.run (oracle G) = true ↔ InterClosed (family (monotone_locallyPersistent G)))) →
    ∃ (G : MonotoneGate α) (_ : ∀ x s, Decidable (G.Enabled x s)), ExtendsStage G w C ∧
      stageBound w C ≤ q.cost (oracle G) := by
  induction q with
  | done b =>
    intro w C pos hst _ hdec
    haveI : ∀ x s, Decidable ((wordGate w).Enabled x s) := fun _ _ => Classical.propDecidable _
    refine ⟨wordGate w, inferInstance, extendsStage_wordGate w C, ?_⟩
    rw [Query.cost_done, Nat.le_zero]
    by_contra hne
    obtain ⟨G, hG, hni⟩ := exists_fork hst (Nat.pos_of_ne_zero hne)
    haveI : ∀ x s, Decidable (G.Enabled x s) := fun _ _ => Classical.propDecidable _
    have hyes : b = true :=
      (hdec (wordGate w) (extendsStage_wordGate w C)).mpr (interClosed_wordGate w)
    exact hni ((hdec G hG).mp hyes)
  | ask x S next ih =>
    intro w C pos hst hcert hdec
    haveI : ∀ x s, Decidable ((wordGate w).Enabled x s) := fun _ _ => Classical.propDecidable _
    obtain ⟨hS, -⟩ := hcert (wordGate w) (extendsStage_wordGate w C) (interClosed_wordGate w)
    obtain ⟨p, hp, rfl⟩ := exists_prefix_of_reachable_wordGate
      (reachable_wordGate_of_leastGate hst.2.2.2 hS)
    obtain ⟨b, w', C', hst', hagree, hbound⟩ := exists_answer hst x hp
    obtain ⟨G, inst, hG, hcost⟩ := ih b hst'
      (fun G _ hG hi => by
        obtain ⟨hGe, hGb⟩ := hagree G hG
        obtain ⟨-, h⟩ := hcert G hGe hi
        rwa [hGb] at h)
      (fun G _ hG => by
        obtain ⟨hGe, hGb⟩ := hagree G hG
        have h := hdec G hGe
        rwa [Query.run, hGb] at h)
    obtain ⟨hGe, hGb⟩ := hagree G hG
    refine ⟨G, inst, hGe, ?_⟩
    rw [Query.cost_ask, hGb]
    omega

end CertifiedAdversary

/-- **The certified lower bound.** On `n ≥ 3` letters, an algorithm that decides poset
antimatroids, and asks only at certified sets on every poset antimatroid, asks at least
`n (n + 1) / 2 - 4` queries against some gate. -/
theorem cost_ge_of_decides_certified {α : Type*} [DecidableEq α] [Fintype α]
    (hn : 3 ≤ Fintype.card α) {q : Query α Bool} (hq : Decides q)
    (hc : ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
      InterClosed (family (monotone_locallyPersistent G)) → Certified (oracle G) [] q) :
    ∃ (G : MonotoneGate α) (_ : ∀ x s, Decidable (G.Enabled x s)),
      Fintype.card α * (Fintype.card α + 1) / 2 - 4 ≤ q.cost (oracle G) := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    omega
  have hst : IsStage ([] : List α) Finset.univ [] :=
    ⟨List.nodup_nil, fun _ _ h => absurd h List.not_mem_nil, fun _ => hne,
      fun _ h => absurd h List.not_mem_nil⟩
  obtain ⟨G, inst, -, hG⟩ := cost_ge_stageBound q hst (fun G _ _ hi => hc G hi)
    fun G _ _ => hq G
  refine ⟨G, inst, le_trans (le_of_eq ?_) hG⟩
  have h := Nat.triangle_succ (Fintype.card α)
  rw [Nat.add_sub_cancel] at h
  simp only [stageBound, Finset.card_univ, List.length_nil, Nat.sub_zero]
  rw [Nat.mul_comm (Fintype.card α) (Fintype.card α + 1), h]
  omega

/-- **The certified lower bound on `Fin n`.** For `n ≥ 3`, an algorithm on `Fin n` that
decides poset antimatroids, and asks only at certified sets on every poset antimatroid, asks
at least `n (n + 1) / 2 - 4` queries against some gate. -/
theorem exists_cost_ge_certified (n : ℕ) (hn : 3 ≤ n) {q : Query (Fin n) Bool}
    (hq : Decides q)
    (hc : ∀ (G : MonotoneGate (Fin n)) [∀ x s, Decidable (G.Enabled x s)],
      InterClosed (family (monotone_locallyPersistent G)) → Certified (oracle G) [] q) :
    ∃ (G : MonotoneGate (Fin n)) (_ : ∀ x s, Decidable (G.Enabled x s)),
      n * (n + 1) / 2 - 4 ≤ q.cost (oracle G) := by
  have h := cost_ge_of_decides_certified (by rwa [Fintype.card_fin]) hq hc
  simpa only [Fintype.card_fin] using h

/-! ## The hidden exception -/

section Exception

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ]

/-- The exception gate of `f : β → τ` on `β ⊕ τ`: a letter of `β` is always enabled; a letter
`x` of `τ` is enabled at a set that holds every letter `y` of `β` with `f y ≠ x`, or two
letters of `τ` other than `x`. Its order puts `y` below `x` exactly when `x` is not the
exception `f y` of `y`. -/
def excGate (f : β → τ) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr x, S => (∀ y : β, f y ≠ x → .inl y ∈ S) ∨
        ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr _, _, _, hst, h => h.imp (fun h y hy => hst (h y hy))
        fun ⟨u, u', h1, h2, h3, h4, h5⟩ => ⟨u, u', h1, h2, h3, hst h4, hst h5⟩

/-- The gate that differs from the exception gate of `f` at one pair: `x` is also enabled at
a set that holds every letter of `β` except `y`, and the exception of `y`. -/
def excAlt (f : β → τ) (y : β) (x : τ) : MonotoneGate (β ⊕ τ) where
  Enabled v S := (excGate f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)
  mono := fun v _ _ hst h => h.imp ((excGate f).mono v _ _ hst)
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun y' hy' => hst (h2 y' hy'), hst h3⟩

/-- The class of the pair `(y, x)` under the exception `v`: the sets that hold every letter of
`β` except `y` and, among the letters of `τ` other than `x`, exactly `v`. -/
def ExcClass (y : β) (v x : τ) (S : Finset (β ⊕ τ)) : Prop :=
  (∀ y' : β, .inl y' ∈ S ↔ y' ≠ y) ∧ ∀ u : τ, u ≠ x → (.inr u ∈ S ↔ u = v)

/-- The list asks `x` at a set of the class of `(y, x)` under the exception `v`. -/
def ExcHit (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (x v : τ) : Prop :=
  ∃ r ∈ l, r.1 = .inr x ∧ ExcClass y v x r.2

variable [Fintype β] [Fintype τ]

instance excGate_decidable (f : β → τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((excGate f).Enabled v S)
  | .inl _, _ => isTrue trivial
  | .inr x, S => inferInstanceAs (Decidable ((∀ y : β, f y ≠ x → .inl y ∈ S) ∨
      ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S))

instance excAlt_decidable (f : β → τ) (y : β) (x : τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((excAlt f y x).Enabled v S) := fun v S =>
  inferInstanceAs (Decidable ((excGate f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)))

omit [Fintype β] [Fintype τ] in
/-- The reachable sets of the exception gate: a letter `x` of `τ` comes with every letter `y`
of `β` whose exception is not `x`. -/
theorem reachable_excGate_iff (f : β → τ) (S : Finset (β ⊕ τ)) :
    Reachable (excGate f).Enabled S ↔
      ∀ x : τ, .inr x ∈ S → ∀ y : β, f y ≠ x → .inl y ∈ S := by
  constructor
  · intro h
    induction h with
    | empty => exact fun x hx => absurd hx (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro x hx y hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rcases hen with h | ⟨u, u', huu, -, -, hu, hu'⟩
        · exact Finset.mem_insert_of_mem (h y hy)
        · by_cases hfu : f y = u
          · exact Finset.mem_insert_of_mem (ih u' hu' y fun h => huu (hfu.symm.trans h))
          · exact Finset.mem_insert_of_mem (ih u hu y hfu)
      · exact Finset.mem_insert_of_mem (ih x hx y hy)
  · intro h
    have h1 : Reachable (excGate f).Enabled (∅ ∪ S.filter fun z => z.isLeft) :=
      reachable_union_enabled (excGate f) Reachable.empty _ fun z hz => by
        obtain ⟨-, hl⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => trivial
        | inr y => simp at hl
    have h2 := reachable_union_enabled (excGate f) h1 (S.filter fun z => z.isRight)
      fun z hz => by
        obtain ⟨hzS, hr⟩ := Finset.mem_filter.mp hz
        cases z with
        | inl b => simp at hr
        | inr x =>
          refine .inl fun y hy => ?_
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h x hzS y hy, rfl⟩)
    have hS : (∅ ∪ S.filter fun z => z.isLeft) ∪ (S.filter fun z => z.isRight) = S := by
      ext z
      cases z <;> simp
    rwa [hS] at h2

omit [Fintype β] [Fintype τ] in
/-- **Target 1.** The exception gate is a poset antimatroid. -/
theorem interClosed_excGate (f : β → τ) :
    InterClosed (family (monotone_locallyPersistent (excGate f))) := by
  intro A B hA hB
  have hA : Reachable (excGate f).Enabled A := hA
  have hB : Reachable (excGate f).Enabled B := hB
  show Reachable (excGate f).Enabled (A ∩ B)
  rw [reachable_excGate_iff] at hA hB ⊢
  intro x hx y hy
  rw [Finset.mem_inter] at hx ⊢
  exact ⟨hA x hx.1 y hy, hB x hx.2 y hy⟩

omit [Fintype τ] in
/-- **Target 2.** The changed gate is not a poset antimatroid. -/
theorem not_interClosed_excAlt (f : β → τ) {y : β} {x : τ} (hx : f y ≠ x) :
    ¬InterClosed (family (monotone_locallyPersistent (excAlt f y x))) := by
  intro hi
  have hinv : ∀ S, Reachable (excAlt f y x).Enabled S → .inr x ∈ S →
      .inl y ∈ S ∨ ∃ u : τ, u ≠ x ∧ .inr u ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s z _ _ hen ih =>
      intro hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rcases hen with (h | ⟨u, -, -, hux, -, hu, -⟩) | ⟨-, -, h⟩
        · exact .inl (Finset.mem_insert_of_mem (h y hx))
        · exact .inr ⟨u, hux, Finset.mem_insert_of_mem hu⟩
        · exact .inr ⟨f y, hx, Finset.mem_insert_of_mem h⟩
      · exact (ih hz).imp Finset.mem_insert_of_mem
          fun ⟨u, hux, hu⟩ => ⟨u, hux, Finset.mem_insert_of_mem hu⟩
  have hL : ∀ T : Finset β, Reachable (excAlt f y x).Enabled (T.image Sum.inl) := by
    intro T
    have h := reachable_union_enabled (excAlt f y x) Reachable.empty (T.image Sum.inl)
      fun z hz => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
        exact .inl trivial
    rwa [Finset.empty_union] at h
  have hA0 := hL (Finset.univ.erase y)
  have hA1 : Reachable (excAlt f y x).Enabled
      (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl)) := by
    refine Reachable.insert hA0 (by simp) (.inl (.inl fun y' hy' => ?_))
    have hne : y' ≠ y := fun h => hy' (h ▸ rfl)
    simp [hne]
  have hA : Reachable (excAlt f y x).Enabled
      (insert (.inr x) (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl))) := by
    refine Reachable.insert hA1 (by simp [Ne.symm hx]) (.inr ⟨rfl, fun y' hy' => ?_, by simp⟩)
    simp [hy']
  have hB0 := hL (Finset.univ.filter fun y' => f y' ≠ x)
  have hB : Reachable (excAlt f y x).Enabled
      (insert (.inr x) ((Finset.univ.filter fun y' => f y' ≠ x).image Sum.inl)) := by
    refine Reachable.insert hB0 (by simp) (.inl (.inl fun y' hy' => ?_))
    simp [hy']
  have hinter := hi _ _ hA hB
  rcases hinv _ hinter (by simp) with h | ⟨u, hux, hu⟩
  · simp at h
  · simp [hux] at hu

/-- **Target 3.** The two gates differ only about `x` at the class of `(y, x)`. -/
theorem oracle_excAlt (f : β → τ) (y : β) (x : τ) (v : β ⊕ τ) (S : Finset (β ⊕ τ))
    (h : oracle (excAlt f y x) v S ≠ oracle (excGate f) v S) :
    v = .inr x ∧ ExcClass y (f y) x S := by
  have key : (excAlt f y x).Enabled v S ∧ ¬(excGate f).Enabled v S := by
    by_contra hk
    refine h (decide_eq_decide.mpr ⟨fun ha => ?_, fun hg => .inl hg⟩)
    by_contra hg
    exact hk ⟨ha, hg⟩
  obtain ⟨ha | ⟨rfl, h1, h2⟩, hg⟩ := key
  · exact absurd ha hg
  have hg' : ¬((∀ y' : β, f y' ≠ x → .inl y' ∈ S) ∨
      ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S) := hg
  have hfx : f y ≠ x := fun hfx => hg' (.inl fun y' hy' => h1 y' fun h => hy' (h ▸ hfx))
  have hy : (.inl y : β ⊕ τ) ∉ S := fun hy => hg' (.inl fun y' _ => by
    by_cases h : y' = y
    · exact h ▸ hy
    · exact h1 y' h)
  refine ⟨rfl, fun y' => ⟨fun hy' h => hy (h ▸ hy'), h1 y'⟩, fun u hux => ⟨fun hu => ?_, ?_⟩⟩
  · by_contra hne
    exact hg' (.inr ⟨u, f y, hne, hux, hfx, hu, h2⟩)
  · rintro rfl
    exact h2

/-- **Target 4.** Against the exception gate of `f`, a deciding algorithm asks every letter
`x` other than the exception of `y` at a set of the class of `(y, x)`. -/
theorem excHit_of_decides {q : Query (β ⊕ τ) Bool} (hq : Decides q) (f : β → τ) {y : β}
    {x : τ} (hx : f y ≠ x) : ExcHit (q.asked (oracle (excGate f))) y x (f y) := by
  by_contra hno
  have hagree : ∀ p ∈ q.asked (oracle (excGate f)),
      oracle (excAlt f y x) p.1 p.2 = oracle (excGate f) p.1 p.2 := by
    intro p hp
    by_contra hne
    obtain ⟨h1, h2⟩ := oracle_excAlt f y x p.1 p.2 hne
    exact hno ⟨p, hp, h1, h2⟩
  have hrun := (Query.asked_congr q hagree).2
  have hyes : q.run (oracle (excGate f)) = true := (hq (excGate f)).mpr (interClosed_excGate f)
  rw [← hrun] at hyes
  exact not_interClosed_excAlt f hx ((hq (excAlt f y x)).mp hyes)

/-! ### Bets

A query about `x` at a set of the class of `(y, x)` under `v` bets that `v` is the exception
of `y`: if it is, the query is one that a deciding algorithm must ask. -/

open Classical in
/-- The bets of the list on the exception `v` of `y`: the letters `x` other than `v` that the
list asks at a set of the class of `(y, x)` under `v`. -/
noncomputable def excBets (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (v : τ) : Finset τ :=
  Finset.univ.filter fun x => x ≠ v ∧ ExcHit l y x v

/-- The query bets on the exception `v` of `y`: it asks a letter `x` other than `v` at a set
of the class of `(y, x)` under `v`. -/
def ExcBet (r : (β ⊕ τ) × Finset (β ⊕ τ)) (y : β) (v : τ) : Prop :=
  ∃ x : τ, x ≠ v ∧ r.1 = .inr x ∧ ExcClass y v x r.2

omit [DecidableEq β] [Fintype β] in
/-- A letter is a bet of the list on `v` when it is not `v` and the list hits it under `v`. -/
theorem mem_excBets {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} {y : β} {v x : τ} :
    x ∈ excBets l y v ↔ x ≠ v ∧ ExcHit l y x v := by
  simp only [excBets, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- The list with one more query hits a class when the list does or the new query does. -/
theorem excHit_append_iff {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y : β} {x v : τ} :
    ExcHit (l ++ [r]) y x v ↔ ExcHit l y x v ∨ (r.1 = .inr x ∧ ExcClass y v x r.2) := by
  constructor
  · rintro ⟨r', hr', h⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact .inl ⟨r', hr', h⟩
    · rw [List.mem_singleton] at hr'
      subst hr'
      exact .inr h
  · rintro (⟨r', hr', h⟩ | h)
    · exact ⟨r', List.mem_append_left _ hr', h⟩
    · exact ⟨r, List.mem_append_right _ (List.mem_singleton_self r), h⟩

omit [DecidableEq β] [Fintype β] in
/-- A query that does not bet on `v` for `y` leaves the bets on `v` for `y` unchanged. -/
theorem excBets_append_of_not {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y : β} {v : τ} (h : ¬ExcBet r y v) :
    excBets (l ++ [r]) y v = excBets l y v := by
  ext x
  rw [mem_excBets, mem_excBets, excHit_append_iff]
  constructor
  · rintro ⟨hxv, h1 | h1⟩
    · exact ⟨hxv, h1⟩
    · exact absurd ⟨x, hxv, h1.1, h1.2⟩ h
  · rintro ⟨hxv, h1⟩
    exact ⟨hxv, .inl h1⟩

omit [DecidableEq β] [Fintype β] in
/-- One more query adds at most one bet. -/
theorem card_excBets_append_le (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    (r : (β ⊕ τ) × Finset (β ⊕ τ)) (y : β) (v : τ) :
    (excBets (l ++ [r]) y v).card ≤ (excBets l y v).card + 1 := by
  by_cases h : ExcBet r y v
  · obtain ⟨x, -, hr, -⟩ := h
    have hsub : excBets (l ++ [r]) y v ⊆ insert x (excBets l y v) := by
      intro z hz
      rw [mem_excBets, excHit_append_iff] at hz
      rcases hz with ⟨hzv, h1 | ⟨h1, -⟩⟩
      · exact Finset.mem_insert_of_mem (mem_excBets.mpr ⟨hzv, h1⟩)
      · rw [Sum.inr.inj (h1.symm.trans hr)]
        exact Finset.mem_insert_self x _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · rw [excBets_append_of_not h]
    exact Nat.le_succ _

omit [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- A query bets on at most one exception of at most one letter. -/
theorem excBet_unique {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y y' : β} {v v' : τ}
    (h : ExcBet r y v) (h' : ExcBet r y' v') : y = y' ∧ v = v' := by
  obtain ⟨x, hxv, hr, hc⟩ := h
  obtain ⟨x', -, hr', hc'⟩ := h'
  obtain rfl : x = x' := Sum.inr.inj (hr.symm.trans hr')
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact ((hc.1 y).mp ((hc'.1 y).mpr hne)) rfl
  · exact (hc'.2 v (Ne.symm hxv)).mp ((hc.2 v (Ne.symm hxv)).mpr rfl)

/-! ### The potential -/

/-- The potential of one letter of `β` with candidates `c` and bet counts `d`: while two
candidates remain, the slacks `θ + 1 - d v` of the candidates, less `θ + 1`, plus
`(θ + 2) (t - 1 - θ)`; at one candidate `v`, `θ + 2` for each missing bet on `v`. -/
def excPhi (θ t : ℕ) (c : Finset τ) (d : τ → ℕ) : ℕ :=
  if 1 < c.card then (∑ v ∈ c, (θ + 1 - d v)) - (θ + 1) + (θ + 2) * (t - 1 - θ)
  else ∑ v ∈ c, (θ + 2) * (t - 1 - d v)

omit [DecidableEq τ] [Fintype τ] in
/-- The potential with two candidates or more. -/
theorem excPhi_open {θ t : ℕ} {c : Finset τ} (d : τ → ℕ) (hc : 1 < c.card) :
    excPhi θ t c d = (∑ v ∈ c, (θ + 1 - d v)) - (θ + 1) + (θ + 2) * (t - 1 - θ) :=
  if_pos hc

omit [DecidableEq τ] [Fintype τ] in
/-- The potential at one candidate. -/
theorem excPhi_singleton (θ t : ℕ) (w : τ) (d : τ → ℕ) :
    excPhi θ t {w} d = (θ + 2) * (t - 1 - d w) := by
  unfold excPhi
  rw [Finset.card_singleton, if_neg (lt_irrefl 1), Finset.sum_singleton]

omit [DecidableEq τ] [Fintype τ] in
/-- The potential depends on the counts of the candidates only. -/
theorem excPhi_congr (θ t : ℕ) (c : Finset τ) {d d' : τ → ℕ} (h : ∀ v ∈ c, d' v = d v) :
    excPhi θ t c d' = excPhi θ t c d := by
  have h1 : ∑ v ∈ c, (θ + 1 - d' v) = ∑ v ∈ c, (θ + 1 - d v) :=
    Finset.sum_congr rfl fun v hv => by rw [h v hv]
  have h2 : ∑ v ∈ c, (θ + 2) * (t - 1 - d' v) = ∑ v ∈ c, (θ + 2) * (t - 1 - d v) :=
    Finset.sum_congr rfl fun v hv => by rw [h v hv]
  simp only [excPhi, h1, h2]

omit [Fintype τ] in
/-- Removing a candidate `v` from two or more costs at most its slack, when a last remaining
candidate has at most `θ` bets. -/
theorem excPhi_erase {θ t : ℕ} {c : Finset τ} {v : τ} (d : τ → ℕ) (hc : 1 < c.card)
    (hv : v ∈ c) (hw : ∀ w, c.erase v = {w} → d w ≤ θ) :
    excPhi θ t c d ≤ excPhi θ t (c.erase v) d + (θ + 1 - d v) := by
  have hsum := Finset.add_sum_erase c (fun v => θ + 1 - d v) hv
  have hcard := Finset.card_erase_of_mem hv
  rw [excPhi_open d hc, ← hsum]
  by_cases h2 : 1 < (c.erase v).card
  · rw [excPhi_open d h2]
    omega
  · obtain ⟨w, hw'⟩ := Finset.card_eq_one.mp (by omega : (c.erase v).card = 1)
    have hdw := hw w hw'
    rw [hw', excPhi_singleton, Finset.sum_singleton]
    have : (θ + 2) * (t - 1 - θ) ≤ (θ + 2) * (t - 1 - d w) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

omit [Fintype τ] in
/-- One more bet on `u` costs at most one while two candidates or more remain. -/
theorem excPhi_record_open {θ t : ℕ} {c : Finset τ} {d d' : τ → ℕ} {u : τ}
    (hc : 1 < c.card) (hd : ∀ v ∈ c, v ≠ u → d' v = d v) (hu : d' u ≤ d u + 1) :
    excPhi θ t c d ≤ excPhi θ t c d' + 1 := by
  rw [excPhi_open d hc, excPhi_open d' hc]
  have hsum : ∑ v ∈ c, (θ + 1 - d v) ≤ ∑ v ∈ c, (θ + 1 - d' v) + 1 := by
    by_cases huc : u ∈ c
    · rw [← Finset.add_sum_erase c _ huc, ← Finset.add_sum_erase c _ huc]
      have h : ∑ v ∈ c.erase u, (θ + 1 - d v) = ∑ v ∈ c.erase u, (θ + 1 - d' v) :=
        Finset.sum_congr rfl fun v hv => by
          rw [hd v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)]
      omega
    · have h : ∑ v ∈ c, (θ + 1 - d v) = ∑ v ∈ c, (θ + 1 - d' v) :=
        Finset.sum_congr rfl fun v hv => by rw [hd v hv fun h => huc (h ▸ hv)]
      omega
  omega

omit [Fintype τ] in
/-- One more bet on `u` costs at most `θ + 2`. -/
theorem excPhi_record {θ t : ℕ} {c : Finset τ} {d d' : τ → ℕ} {u : τ}
    (hd : ∀ v ∈ c, v ≠ u → d' v = d v) (hu : d' u ≤ d u + 1) :
    excPhi θ t c d ≤ excPhi θ t c d' + (θ + 2) := by
  by_cases hc : 1 < c.card
  · have := excPhi_record_open (θ := θ) (t := t) hc hd hu
    omega
  · rcases Nat.eq_zero_or_pos c.card with h0 | h0
    · rw [Finset.card_eq_zero.mp h0]
      simp [excPhi]
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by omega : c.card = 1)
      rw [excPhi_singleton, excPhi_singleton]
      by_cases hwu : w = u
      · subst hwu
        calc (θ + 2) * (t - 1 - d w) ≤ (θ + 2) * ((t - 1 - d' w) + 1) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = (θ + 2) * (t - 1 - d' w) + (θ + 2) := by ring
      · rw [hd w (Finset.mem_singleton_self w) hwu]
        exact Nat.le_add_right _ _

/-- The potential of a stage: the potentials of the letters of `β`, with the bets of the
list. -/
noncomputable def excPot (θ : ℕ) (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) :
    ℕ :=
  ∑ y, excPhi θ (Fintype.card τ) (C y) fun v => (excBets l y v).card

omit [DecidableEq β] in
/-- When the candidates and the bets change only at the letter `y0`, the potential drops at
most as much as the potential of `y0`. -/
theorem excPot_le_of_local {θ B : ℕ} {C C' : β → Finset τ}
    {l l' : List ((β ⊕ τ) × Finset (β ⊕ τ))} (y0 : β) (hC : ∀ y, y ≠ y0 → C' y = C y)
    (hl : ∀ y, y ≠ y0 → ∀ v, excBets l' y v = excBets l y v)
    (h : excPhi θ (Fintype.card τ) (C y0) (fun v => (excBets l y0 v).card) ≤
      excPhi θ (Fintype.card τ) (C' y0) (fun v => (excBets l' y0 v).card) + B) :
    excPot θ C l ≤ excPot θ C' l' + B := by
  classical
  unfold excPot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
  have hrest : ∑ y ∈ Finset.univ.erase y0,
      excPhi θ (Fintype.card τ) (C y) (fun v => (excBets l y v).card) =
      ∑ y ∈ Finset.univ.erase y0,
        excPhi θ (Fintype.card τ) (C' y) (fun v => (excBets l' y v).card) :=
    Finset.sum_congr rfl fun y hy => by
      have hy0 := Finset.ne_of_mem_erase hy
      rw [hC y hy0]
      simp only [hl y hy0]
  omega

omit [DecidableEq β] in
/-- A query that bets on nothing leaves the potential unchanged. -/
theorem excPot_append_of_none {θ : ℕ} {C : β → Finset τ}
    {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} {r : (β ⊕ τ) × Finset (β ⊕ τ)}
    (h : ∀ y v, ¬ExcBet r y v) : excPot θ C (l ++ [r]) = excPot θ C l := by
  unfold excPot
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [excBets_append_of_not (h y _)]

/-! ### Stages and answers -/

/-- A stage of the adversary: nonempty candidates `C y` for the exception of each letter `y`
of `β`; while `y` has two candidates or more, each candidate has at most `θ` bets and no
candidate is hit under another one. -/
def ExcInv (θ : ℕ) (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) : Prop :=
  (∀ y, (C y).Nonempty) ∧
    (∀ y, 1 < (C y).card → ∀ v ∈ C y, (excBets l y v).card ≤ θ) ∧
    ∀ y, 1 < (C y).card → ∀ v ∈ C y, ∀ x ∈ C y, x ≠ v → ¬ExcHit l y x v

/-- The adversary answers the query `r` at a stage: an answer `b` and smaller candidates that
form a stage with the query recorded, such that every exception function within the new
candidates gives the answer `b`, while the potential drops by at most `θ + 2`. -/
def ExcAnswers (θ : ℕ) (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    (r : (β ⊕ τ) × Finset (β ⊕ τ)) : Prop :=
  ∃ (b : Bool) (C' : β → Finset τ), (∀ y, C' y ⊆ C y) ∧ ExcInv θ C' (l ++ [r]) ∧
    (∀ f : β → τ, (∀ y, f y ∈ C' y) → oracle (excGate f) r.1 r.2 = b) ∧
    excPot θ C l ≤ excPot θ C' (l ++ [r]) + (θ + 2)
omit [DecidableEq β] [Fintype β] in
omit [DecidableEq β] in
/-- Smaller nonempty candidates form a stage with the query recorded when every bet of the
query on a candidate of a letter with two candidates or more leaves at most `θ` bets and
asks a letter that is no longer a candidate. -/
theorem excInv_step {θ : ℕ} {C C' : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : ExcInv θ C l) (hsub : ∀ y, C' y ⊆ C y)
    (hne : ∀ y, (C' y).Nonempty)
    (hbet : ∀ y v x, x ≠ v → r.1 = .inr x → ExcClass y v x r.2 → 1 < (C' y).card →
      v ∈ C' y → (excBets (l ++ [r]) y v).card ≤ θ ∧ x ∉ C' y) :
    ExcInv θ C' (l ++ [r]) := by
  obtain ⟨-, h2, h3⟩ := hinv
  have hopen : ∀ y, 1 < (C' y).card → 1 < (C y).card := fun y h =>
    lt_of_lt_of_le h (Finset.card_le_card (hsub y))
  refine ⟨hne, fun y hy v hv => ?_, fun y hy v hv x hx hxv h => ?_⟩
  · by_cases hb : ExcBet r y v
    · obtain ⟨x, hxv, hr, hc⟩ := hb
      exact (hbet y v x hxv hr hc hy hv).1
    · rw [excBets_append_of_not hb]
      exact h2 y (hopen y hy) v (hsub y hv)
  · rcases excHit_append_iff.mp h with h | ⟨hr, hc⟩
    · exact h3 y (hopen y hy) v (hsub y hv) x (hsub y hx) hxv h
    · exact (hbet y v x hxv hr hc hy hv).2 hx

/-- A query that bets on nothing is answered by `b` without a change of candidates when every
exception function within the candidates gives `b`. -/
theorem excAnswers_of_none {θ : ℕ} {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : ExcInv θ C l) (b : Bool)
    (hbet : ∀ y v, ¬ExcBet r y v)
    (horacle : ∀ f : β → τ, (∀ y, f y ∈ C y) → oracle (excGate f) r.1 r.2 = b) :
    ExcAnswers θ C l r := by
  refine ⟨b, C, fun y => subset_rfl, excInv_step hinv (fun y => subset_rfl) hinv.1
    fun y v x hxv hr hc => absurd ⟨x, hxv, hr, hc⟩ (hbet y v), horacle, ?_⟩
  rw [excPot_append_of_none hbet]
  exact Nat.le_add_right _ _

/-- A query whose bets all concern the letter `y0` is answered by `b` with new candidates `c`
for `y0` when the bets on candidates in `c` stay within the stage, every exception function
within the candidates and `c` gives `b`, and the potential of `y0` drops by at most
`θ + 2`. -/
theorem excAnswers_of_local {θ : ℕ} {C : β → Finset τ}
    {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} {r : (β ⊕ τ) × Finset (β ⊕ τ)}
    (hinv : ExcInv θ C l) (y0 : β) (c : Finset τ) (b : Bool) (hc : c ⊆ C y0)
    (hne : c.Nonempty) (hbet : ∀ y v, ExcBet r y v → y = y0)
    (hbet' : ∀ v x, x ≠ v → r.1 = .inr x → ExcClass y0 v x r.2 → 1 < c.card → v ∈ c →
      (excBets (l ++ [r]) y0 v).card ≤ θ ∧ x ∉ c)
    (horacle : ∀ f : β → τ, f y0 ∈ c → (∀ y, f y ∈ C y) → oracle (excGate f) r.1 r.2 = b)
    (hphi : excPhi θ (Fintype.card τ) (C y0) (fun v => (excBets l y0 v).card) ≤
      excPhi θ (Fintype.card τ) c (fun v => (excBets (l ++ [r]) y0 v).card) + (θ + 2)) :
    ExcAnswers θ C l r := by
  have hsub : ∀ y, Function.update C y0 c y ⊆ C y := by
    intro y
    by_cases hy : y = y0
    · subst hy
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hy]
  refine ⟨b, Function.update C y0 c, hsub,
    excInv_step hinv hsub (fun y => ?_) (fun y v x hxv hr hcl => ?_),
    fun f hf => horacle f ?_ fun y => hsub y (hf y), ?_⟩
  · by_cases hy : y = y0
    · subst hy
      rw [Function.update_self]
      exact hne
    · rw [Function.update_of_ne hy]
      exact hinv.1 y
  · obtain rfl := hbet y v ⟨x, hxv, hr, hcl⟩
    rw [Function.update_self]
    exact hbet' v x hxv hr hcl
  · have h := hf y0
    rwa [Function.update_self] at h
  · refine excPot_le_of_local y0 (fun y hy => Function.update_of_ne hy _ _)
      (fun y hy v => excBets_append_of_not fun h => hy (hbet y v h)) ?_
    rw [Function.update_self]
    exact hphi

/-- Without the threshold, the exception gate enables `x` exactly by the lower condition. -/
theorem oracle_excGate_inr (f : β → τ) (x : τ) (S : Finset (β ⊕ τ))
    (hth : ¬∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S) :
    oracle (excGate f) (.inr x) S = decide (∀ y : β, f y ≠ x → .inl y ∈ S) :=
  decide_eq_decide.mpr (or_iff_left hth)

omit [DecidableEq τ] [Fintype τ] in
/-- A finite set that holds `x` and is not `{x}` has two elements or more. -/
theorem one_lt_card_of_mem_ne {c : Finset τ} {x : τ} (hx : x ∈ c) (hc : c ≠ {x}) :
    1 < c.card := by
  by_contra h
  have hpos := Finset.card_pos.mpr ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : c.card = 1)
  rw [Finset.mem_singleton] at hx
  exact hc (by rw [hx])

/-- **The answer outside the classes.** A query about `x` at a set without the threshold, in
no class, that misses a letter `y0` of `β` with candidates other than `{x}`, is answered
`false`: `x` stops being a candidate for `y0`. -/
theorem excAnswers_noClass {θ : ℕ} {C : β → Finset τ}
    {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} (hinv : ExcInv θ C l) {x : τ}
    {S : Finset (β ⊕ τ)} {y0 : β}
    (hth : ¬∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S)
    (hy0 : (.inl y0 : β ⊕ τ) ∉ S) (hC : C y0 ≠ {x}) (hbet : ∀ y v, ¬ExcBet (.inr x, S) y v) :
    ExcAnswers θ C l (.inr x, S) := by
  have hne : ((C y0).erase x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff, not_or]
    exact ⟨Finset.nonempty_iff_ne_empty.mp (hinv.1 y0), hC⟩
  refine excAnswers_of_local hinv y0 ((C y0).erase x) false (Finset.erase_subset _ _) hne
    (fun y v h => absurd h (hbet y v))
    (fun v x' hxv hr hc => absurd ⟨x', hxv, hr, hc⟩ (hbet y0 v)) (fun f hf _ => ?_) ?_
  · show oracle (excGate f) (.inr x) S = false
    rw [oracle_excGate_inr f x S hth]
    exact decide_eq_false fun h => hy0 (h y0 (Finset.ne_of_mem_erase hf))
  · rw [excPhi_congr θ (Fintype.card τ) ((C y0).erase x) (d := fun v => (excBets l y0 v).card)
      fun v _ => congrArg Finset.card (excBets_append_of_not (hbet y0 v))]
    by_cases hx : x ∈ C y0
    · have hopen := one_lt_card_of_mem_ne hx hC
      have := excPhi_erase (θ := θ) (t := Fintype.card τ) (fun v => (excBets l y0 v).card)
        hopen hx fun w hw => hinv.2.1 y0 hopen w
          (Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w))
      omega
    · rw [Finset.erase_eq_of_notMem hx]
      exact Nat.le_add_right _ _

omit [Fintype τ] in
/-- The potential when a bet on `u` leaves `x` as the only candidate of the two. -/
theorem excPhi_class_pair {θ t : ℕ} {c : Finset τ} {x u : τ} {d d' : τ → ℕ}
    (hx : x ∈ c) (hu : u ∈ c) (hux : u ≠ x) (h2 : c.card = 2)
    (hdd : ∀ v ∈ c, v ≠ u → d' v = d v) (hθ : ∀ v ∈ c, d v ≤ θ) :
    excPhi θ t c d ≤ excPhi θ t {x} d' + (θ + 2) := by
  have hopen : 1 < c.card := by omega
  have herase : c.erase u = {x} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hu]; omega : (c.erase u).card = 1)
    have hxw : x ∈ c.erase u := Finset.mem_erase.mpr ⟨Ne.symm hux, hx⟩
    rw [hw, Finset.mem_singleton] at hxw
    rw [hw, hxw]
  have h1 := excPhi_erase (t := t) d hopen hu fun w hw =>
    hθ w (Finset.mem_of_mem_erase (hw ▸ Finset.mem_singleton_self w))
  have h3 : excPhi θ t {x} d' = excPhi θ t {x} d := excPhi_congr θ t {x} fun v hv => by
    rw [Finset.mem_singleton.mp hv]
    exact hdd x hx (Ne.symm hux)
  rw [herase] at h1
  omega

omit [Fintype τ] in
/-- The potential when a bet on `u` removes the candidate `x`, and then `u` once its bets
exceed `θ`. -/
theorem excPhi_class_drop {θ t : ℕ} {c : Finset τ} {x u : τ} {d d' : τ → ℕ}
    (hx : x ∈ c) (hc : c ≠ {x}) (hpair : ¬(u ∈ c ∧ c.card = 2))
    (hdd : ∀ v ∈ c, v ≠ u → d' v = d v) (hdu : d' u ≤ d u + 1) (hθ : ∀ v ∈ c, d v ≤ θ) :
    excPhi θ t c d ≤ excPhi θ t (c.erase x) d' + (θ + 2) ∧
      (u ∈ c.erase x → θ < d' u →
        excPhi θ t c d ≤ excPhi θ t ((c.erase x).erase u) d' + (θ + 2)) := by
  have hopen := one_lt_card_of_mem_ne hx hc
  have hcx := Finset.card_erase_of_mem hx
  have h1 := excPhi_record_open (θ := θ) (t := t) hopen hdd hdu
  have h2 := excPhi_erase (θ := θ) (t := t) d' hopen hx fun w hw => by
    have hw' : w ∈ c.erase x := hw ▸ Finset.mem_singleton_self w
    have hwc := Finset.mem_of_mem_erase hw'
    have hwu : w ≠ u := by
      rintro rfl
      refine hpair ⟨hwc, ?_⟩
      rw [hw, Finset.card_singleton] at hcx
      omega
    rw [hdd w hwc hwu]
    exact hθ w hwc
  refine ⟨by omega, fun hu hov => ?_⟩
  have hc1 : 1 < (c.erase x).card := by
    have h4 : c.card ≠ 2 := fun h => hpair ⟨Finset.mem_of_mem_erase hu, h⟩
    omega
  have h3 := excPhi_erase (θ := θ) (t := t) d' hc1 hu fun w hw => by
    have hw' : w ∈ (c.erase x).erase u := hw ▸ Finset.mem_singleton_self w
    have hwc := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw')
    rw [hdd w hwc (Finset.ne_of_mem_erase hw')]
    exact hθ w hwc
  omega

omit [Fintype τ] in
/-- The potential when a bet on `u` removes `u` once its bets exceed `θ`. -/
theorem excPhi_class_overflow {θ t : ℕ} {c : Finset τ} {u : τ} {d d' : τ → ℕ}
    (hu : u ∈ c) (hopen : 1 < c.card) (hov : θ < d' u)
    (hdd : ∀ v ∈ c, v ≠ u → d' v = d v) (hdu : d' u ≤ d u + 1) (hθ : ∀ v ∈ c, d v ≤ θ) :
    excPhi θ t c d ≤ excPhi θ t (c.erase u) d' + (θ + 2) := by
  have h1 := excPhi_record_open (θ := θ) (t := t) hopen hdd hdu
  have h3 := excPhi_erase (θ := θ) (t := t) d' hopen hu fun w hw => by
    have hw' : w ∈ c.erase u := hw ▸ Finset.mem_singleton_self w
    have hwc := Finset.mem_of_mem_erase hw'
    rw [hdd w hwc (Finset.ne_of_mem_erase hw')]
    exact hθ w hwc
  omega

/-- **The answer in a class.** A query about `x` at a set of the class of `(y0, x)` under
`u` is answered `true` when `x` is the only candidate for `y0`, or when `x` and `u` are the
two candidates; otherwise it is answered `false`, `x` stops being a candidate, and so does
`u` once its bets exceed `θ` while two candidates or more remain. -/
theorem excAnswers_class {θ : ℕ} {C : β → Finset τ}
    {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} (hinv : ExcInv θ C l) {x u : τ}
    {S : Finset (β ⊕ τ)} {y0 : β} (hux : u ≠ x) (hcl : ExcClass y0 u x S) :
    ExcAnswers θ C l (.inr x, S) := by
  have hbet0 : ExcBet (.inr x, S) y0 u := ⟨x, Ne.symm hux, rfl, hcl⟩
  have hbet : ∀ y v, ExcBet (.inr x, S) y v → y = y0 ∧ v = u :=
    fun y v h => excBet_unique h hbet0
  have hbet' : ∀ v x', x' ≠ v → ((.inr x, S) : (β ⊕ τ) × Finset (β ⊕ τ)).1 = .inr x' →
      ExcClass y0 v x' S → v = u ∧ x' = x := fun v x' hxv hr hc =>
    ⟨(hbet y0 v ⟨x', hxv, hr, hc⟩).2, (Sum.inr.inj hr).symm⟩
  have horacle : ∀ f : β → τ, oracle (excGate f) (.inr x) S = decide (f y0 = x) := by
    intro f
    have hth : ¬∃ u₁ u₂ : τ, u₁ ≠ u₂ ∧ u₁ ≠ x ∧ u₂ ≠ x ∧ .inr u₁ ∈ S ∧ .inr u₂ ∈ S := by
      rintro ⟨u₁, u₂, h12, h1x, h2x, h1, h2⟩
      exact h12 (((hcl.2 u₁ h1x).mp h1).trans ((hcl.2 u₂ h2x).mp h2).symm)
    rw [oracle_excGate_inr f x S hth]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h y hy => ?_⟩
    · by_contra hne
      exact (hcl.1 y0).mp (h y0 hne) rfl
    · exact (hcl.1 y).mpr fun hyy => hy (hyy ▸ h)
  have hfalse : ∀ c : Finset τ, x ∉ c → ∀ f : β → τ, f y0 ∈ c →
      oracle (excGate f) ((.inr x, S) : (β ⊕ τ) × Finset (β ⊕ τ)).1
        ((.inr x, S) : (β ⊕ τ) × Finset (β ⊕ τ)).2 = false := fun c hxc f hf => by
    show oracle (excGate f) (.inr x) S = false
    rw [horacle f]
    exact decide_eq_false fun h => hxc (h ▸ hf)
  have hdd : ∀ v ∈ C y0, v ≠ u →
      (excBets (l ++ [(.inr x, S)]) y0 v).card = (excBets l y0 v).card :=
    fun v _ hv => congrArg Finset.card (excBets_append_of_not fun h => hv (hbet y0 v h).2)
  have hdu := card_excBets_append_le l (.inr x, S) y0 u
  by_cases hx : x ∈ C y0
  · by_cases h0 : C y0 = {x}
    · refine excAnswers_of_local hinv y0 (C y0) true subset_rfl (hinv.1 y0)
        (fun y v h => (hbet y v h).1)
        (fun v x' _ _ _ h1 _ => absurd h1 (by rw [h0, Finset.card_singleton]; exact lt_irrefl 1))
        (fun f hf _ => ?_) (excPhi_record hdd hdu)
      show oracle (excGate f) (.inr x) S = true
      rw [horacle f]
      rw [h0] at hf
      exact decide_eq_true (Finset.mem_singleton.mp hf)
    · have hopen := one_lt_card_of_mem_ne hx h0
      have hθ := hinv.2.1 y0 hopen
      by_cases hpair : u ∈ C y0 ∧ (C y0).card = 2
      · refine excAnswers_of_local hinv y0 {x} true (Finset.singleton_subset_iff.mpr hx)
          (Finset.singleton_nonempty x) (fun y v h => (hbet y v h).1)
          (fun v x' _ _ _ h1 _ => absurd h1 (by rw [Finset.card_singleton]; exact lt_irrefl 1))
          (fun f hf _ => ?_) (excPhi_class_pair hx hpair.1 hux hpair.2 hdd hθ)
        show oracle (excGate f) (.inr x) S = true
        rw [horacle f]
        exact decide_eq_true (Finset.mem_singleton.mp hf)
      · obtain ⟨hb2, hb1⟩ := excPhi_class_drop (t := Fintype.card τ) hx h0 hpair hdd hdu hθ
        have hc1 : ((C y0).erase x).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff, not_or]
          exact ⟨Finset.nonempty_iff_ne_empty.mp (hinv.1 y0), h0⟩
        by_cases hov : u ∈ (C y0).erase x ∧ θ < (excBets (l ++ [(.inr x, S)]) y0 u).card
        · have hne : (((C y0).erase x).erase u).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hov.1, Finset.card_erase_of_mem hx]
            have h4 : (C y0).card ≠ 2 := fun h => hpair ⟨Finset.mem_of_mem_erase hov.1, h⟩
            omega
          refine excAnswers_of_local hinv y0 (((C y0).erase x).erase u) false
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hne
            (fun y v h => (hbet y v h).1) (fun v x' hxv hr hc _ hv => ?_)
            (fun f hf _ => hfalse _ ?_ f hf) (hb1 hov.1 hov.2)
          · obtain ⟨rfl, -⟩ := hbet' v x' hxv hr hc
            exact absurd hv (Finset.notMem_erase _ _)
          · exact fun h => Finset.notMem_erase x _ (Finset.mem_of_mem_erase h)
        · refine excAnswers_of_local hinv y0 ((C y0).erase x) false (Finset.erase_subset _ _) hc1
            (fun y v h => (hbet y v h).1) (fun v x' hxv hr hc _ hv => ?_)
            (fun f hf _ => hfalse _ (Finset.notMem_erase x _) f hf) hb2
          obtain ⟨rfl, rfl⟩ := hbet' v x' hxv hr hc
          exact ⟨not_lt.mp fun h => hov ⟨hv, h⟩, Finset.notMem_erase _ _⟩
  · by_cases hov : u ∈ C y0 ∧ 1 < (C y0).card ∧
        θ < (excBets (l ++ [(.inr x, S)]) y0 u).card
    · have hne : ((C y0).erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hov.1]
        omega
      refine excAnswers_of_local hinv y0 ((C y0).erase u) false (Finset.erase_subset _ _) hne
        (fun y v h => (hbet y v h).1) (fun v x' hxv hr hc _ hv => ?_)
        (fun f hf _ => hfalse _ (fun h => hx (Finset.mem_of_mem_erase h)) f hf)
        (excPhi_class_overflow hov.1 hov.2.1 hov.2.2 hdd hdu (hinv.2.1 y0 hov.2.1))
      obtain ⟨rfl, -⟩ := hbet' v x' hxv hr hc
      exact absurd hv (Finset.notMem_erase _ _)
    · refine excAnswers_of_local hinv y0 (C y0) false subset_rfl (hinv.1 y0)
        (fun y v h => (hbet y v h).1) (fun v x' hxv hr hc hopen hv => ?_)
        (fun f hf _ => hfalse _ hx f hf) (excPhi_record hdd hdu)
      obtain ⟨rfl, rfl⟩ := hbet' v x' hxv hr hc
      exact ⟨not_lt.mp fun h => hov ⟨hv, hopen, h⟩, hx⟩

/-- **The adversary's answer.** At every stage the adversary answers every query. -/
theorem exists_excAnswers {θ : ℕ} {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (hinv : ExcInv θ C l) (r : (β ⊕ τ) × Finset (β ⊕ τ)) : ExcAnswers θ C l r := by
  obtain ⟨w, S⟩ := r
  cases w with
  | inl b0 =>
    exact excAnswers_of_none hinv true (fun y v ⟨x, _, hr, _⟩ => nomatch hr)
      fun f _ => decide_eq_true trivial
  | inr x =>
    by_cases hth : ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S
    · refine excAnswers_of_none hinv true (fun y v ⟨x', _, hr, hc⟩ => ?_)
        fun f _ => decide_eq_true (.inr hth)
      obtain rfl : x = x' := Sum.inr.inj hr
      obtain ⟨u, u', huu, hux, hu'x, hu, hu'⟩ := hth
      exact huu (((hc.2 u hux).mp hu).trans ((hc.2 u' hu'x).mp hu').symm)
    · by_cases hcls : ∃ y0 u, u ≠ x ∧ ExcClass y0 u x S
      · obtain ⟨y0, u, hux, hcl⟩ := hcls
        exact excAnswers_class hinv hux hcl
      · have hbet : ∀ y v, ¬ExcBet (.inr x, S) y v := fun y v ⟨x', hxv, hr, hc⟩ => by
          obtain rfl : x = x' := Sum.inr.inj hr
          exact hcls ⟨y, v, Ne.symm hxv, hc⟩
        by_cases hA : ∀ y, (.inl y : β ⊕ τ) ∉ S → C y = {x}
        · refine excAnswers_of_none hinv true hbet fun f hf => ?_
          show oracle (excGate f) (.inr x) S = true
          rw [oracle_excGate_inr f x S hth]
          refine decide_eq_true fun y hy => ?_
          by_contra hyS
          have h := hf y
          rw [hA y hyS, Finset.mem_singleton] at h
          exact hy h
        · push Not at hA
          obtain ⟨y0, hy0, hC⟩ := hA
          exact excAnswers_noClass hinv hth hy0 hC hbet

/-- **The adversary bound.** From a stage, against the exception gate of some exception
function within the candidates, either the algorithm misses a required hit or it asks at
least the potential of the stage, scaled by `θ + 2`. -/
theorem exc_adversary (θ : ℕ) (q : Query (β ⊕ τ) Bool) :
    ∀ (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))), ExcInv θ C l →
      ∃ f : β → τ, (∀ y, f y ∈ C y) ∧
        ((∀ y x, f y ≠ x → ExcHit (l ++ q.asked (oracle (excGate f))) y x (f y)) →
          excPot θ C l ≤ (θ + 2) * q.cost (oracle (excGate f))) := by
  induction q with
  | done b =>
    intro C l hinv
    choose g hg using hinv.1
    by_cases hop : ∃ y, 1 < (C y).card
    · obtain ⟨y0, hy0⟩ := hop
      obtain ⟨v, hv, x, hx, hvx⟩ := Finset.one_lt_card.mp hy0
      refine ⟨Function.update g y0 v, fun y => ?_, fun hhit => ?_⟩
      · by_cases hy : y = y0
        · subst hy
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne hy]
          exact hg y
      · have h := hhit y0 x (by rw [Function.update_self]; exact hvx)
        rw [Function.update_self] at h
        simp only [Query.asked, List.append_nil] at h
        exact absurd h (hinv.2.2 y0 hy0 v hv x hx (Ne.symm hvx))
    · push Not at hop
      have hCg : ∀ y, C y = {g y} := fun y => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
          (le_antisymm (hop y) (Finset.card_pos.mpr ⟨g y, hg y⟩))
        have h := hg y
        rw [ha, Finset.mem_singleton] at h
        rw [ha, h]
      refine ⟨g, hg, fun hhit => ?_⟩
      rw [Query.cost_done, Nat.mul_zero, Nat.le_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [hCg y, excPhi_singleton]
      have hbets : excBets l y (g y) = Finset.univ.erase (g y) := by
        ext x
        rw [mem_excBets, Finset.mem_erase]
        refine ⟨fun h => ⟨h.1, Finset.mem_univ x⟩, fun h => ⟨h.1, ?_⟩⟩
        have h2 := hhit y x (Ne.symm h.1)
        simpa only [Query.asked, List.append_nil] using h2
      rw [hbets, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.sub_self,
        Nat.mul_zero]
  | ask w S next ih =>
    intro C l hinv
    obtain ⟨b, C', hsub, hinv', horacle, hpot⟩ := exists_excAnswers hinv (w, S)
    obtain ⟨f, hf, himp⟩ := ih b C' (l ++ [(w, S)]) hinv'
    refine ⟨f, fun y => hsub y (hf y), fun hhit => ?_⟩
    have hb : oracle (excGate f) w S = b := horacle f hf
    have hasked : (Query.ask w S next).asked (oracle (excGate f)) =
        (w, S) :: (next b).asked (oracle (excGate f)) := by
      simp only [Query.asked, hb]
    have h := himp fun y x hx => by
      have h1 := hhit y x hx
      rwa [hasked, ← List.singleton_append, ← List.append_assoc] at h1
    rw [Query.cost_ask, hb, Nat.mul_add, Nat.mul_one]
    omega

omit [DecidableEq β] [Fintype β] in
/-- The empty list has no bets. -/
theorem excBets_nil (y : β) (v : τ) : excBets [] y v = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨-, r, hr, -⟩ := mem_excBets.mp hx
    exact absurd hr List.not_mem_nil

omit [DecidableEq β] [Fintype β] in
/-- All letters of `τ` as candidates for every letter of `β`, before any query, form a
stage. -/
theorem excInv_init [Nonempty τ] (θ : ℕ) :
    ExcInv θ (fun _ : β => (Finset.univ : Finset τ)) [] := by
  refine ⟨fun _ => Finset.univ_nonempty, fun y _ v _ => ?_, fun y _ v _ x _ _ h => ?_⟩
  · rw [excBets_nil, Finset.card_empty]
    exact Nat.zero_le θ
  · obtain ⟨r, hr, -⟩ := h
    exact absurd hr List.not_mem_nil

omit [DecidableEq β] in
/-- The potential of the initial stage is at least the bound of the main theorem. -/
theorem le_excPot_init (θ : ℕ) :
    Fintype.card β * ((Fintype.card τ - 1) * (θ + 1) + (θ + 2) * (Fintype.card τ - 1 - θ)) ≤
      excPot θ (fun _ : β => (Finset.univ : Finset τ)) [] := by
  by_cases ht : 1 < Fintype.card τ
  · have hphi : ∀ y : β, excPhi θ (Fintype.card τ) Finset.univ
        (fun v => (excBets ([] : List ((β ⊕ τ) × Finset (β ⊕ τ))) y v).card) =
        (Fintype.card τ - 1) * (θ + 1) + (θ + 2) * (Fintype.card τ - 1 - θ) := by
      intro y
      rw [excPhi_open _ (by rwa [Finset.card_univ])]
      simp only [excBets_nil, Finset.card_empty, Nat.sub_zero, Finset.sum_const,
        Finset.card_univ, smul_eq_mul]
      rw [Nat.sub_one_mul]
    unfold excPot
    rw [Finset.sum_congr rfl fun y _ => hphi y, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  · have h0 : Fintype.card τ - 1 = 0 := by omega
    rw [h0, Nat.zero_mul, Nat.zero_sub, Nat.mul_zero, Nat.zero_add, Nat.mul_zero]
    exact Nat.zero_le _

/-- **Target 5, the main theorem.** For every threshold `θ`, a deciding algorithm asks, against
the exception gate of some `f`, at least the stated number of queries, scaled by `θ + 2`. -/
theorem cost_ge_of_decides_exception [Nonempty τ] (θ : ℕ) {q : Query (β ⊕ τ) Bool}
    (hq : Decides q) :
    ∃ f : β → τ, Fintype.card β *
        ((Fintype.card τ - 1) * (θ + 1) + (θ + 2) * (Fintype.card τ - 1 - θ)) ≤
      (θ + 2) * q.cost (oracle (excGate f)) := by
  obtain ⟨f, -, himp⟩ := exc_adversary θ q _ [] (excInv_init (β := β) θ)
  refine ⟨f, (le_excPot_init θ).trans (himp fun y x hx => ?_)⟩
  rw [List.nil_append]
  exact excHit_of_decides hq f hx

end Exception

/-- **Target 6.** On `2 (k² + 1)` letters a deciding algorithm asks at least
`2 (k² + 1) (k² - k + 1)` queries against some gate: `n² / 2 - n k`. -/
theorem exists_cost_ge_exception (k : ℕ) (hk : 2 ≤ k)
    {q : Query (Fin (k ^ 2 + 1) ⊕ Fin (k ^ 2 + 1)) Bool} (hq : Decides q) :
    ∃ (G : MonotoneGate (Fin (k ^ 2 + 1) ⊕ Fin (k ^ 2 + 1)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      2 * (k ^ 2 + 1) * (k ^ 2 - k + 1) ≤ q.cost (oracle G) := by
  obtain ⟨f, hf⟩ := cost_ge_of_decides_exception (k - 2) hq
  refine ⟨excGate f, excGate_decidable f, ?_⟩
  rw [Fintype.card_fin] at hf
  generalize q.cost (oracle (excGate f)) = N at hf ⊢
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e0 : m + 2 - 2 = m := by omega
  have e1 : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
  rw [e0, e1] at hf
  rw [e1]
  have e3 : m ^ 2 + 4 * m + 4 + 1 - 1 - m = m ^ 2 + 3 * m + 4 := by omega
  have e2 : m ^ 2 + 4 * m + 4 + 1 - 1 = m ^ 2 + 4 * m + 4 := by omega
  have e4 : m ^ 2 + 4 * m + 4 - (m + 2) + 1 = m ^ 2 + 3 * m + 3 := by omega
  rw [e3, e2] at hf
  rw [e4]
  have key : (m ^ 2 + 4 * m + 4 + 1) *
      ((m ^ 2 + 4 * m + 4) * (m + 1) + (m + 2) * (m ^ 2 + 3 * m + 4)) =
      (m + 2) * (2 * (m ^ 2 + 4 * m + 4 + 1) * (m ^ 2 + 3 * m + 3)) := by ring
  rw [key] at hf
  exact Nat.le_of_mul_le_mul_left hf (by omega)

/-! ## The hybrid gate

`hybGate f` has the reachable sets of `excGate f` and also enables a letter `x` of `τ` at a
set with every letter of `β` but `y` and a letter `u ≠ x` of `τ` other than `f y`. A deciding
algorithm asks every `x ≠ f y` at the needle set of `y` under `f y`. Each query removes at most
one candidate for an exception or pays at most one needle under the last candidate, so each
letter of `β` costs `2 (card τ - 1)` queries. -/

section Hybrid

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ]

/-- The hybrid gate of `f`: a letter of `β` is always enabled; a letter `x` of `τ` is
enabled at a set that holds it, or where the exception gate enables it, or that holds
every letter of `β` but some `y` together with a letter `u ≠ x` of `τ` that is not
the exception of `y`. -/
def hybGate (f : β → τ) : MonotoneGate (β ⊕ τ) where
  Enabled
    | .inl _, _ => True
    | .inr x, S => .inr x ∈ S ∨ (excGate f).Enabled (.inr x) S ∨
        ∃ y u, u ≠ x ∧ f y ≠ u ∧ .inr u ∈ S ∧ ∀ y' : β, y' ≠ y → .inl y' ∈ S
  mono
    | .inl _, _, _, _, _ => trivial
    | .inr x, _, _, hst, h => h.imp (fun h => hst h) fun h =>
        h.imp ((excGate f).mono (.inr x) _ _ hst)
          fun ⟨y, u, h1, h2, h3, h4⟩ => ⟨y, u, h1, h2, hst h3, fun y' hy' => hst (h4 y' hy')⟩

/-- `S` is the needle set of `y` under `u`: every letter of `β` but `y`, and of `τ`
only `u`. -/
def HybClass (y : β) (u : τ) (S : Finset (β ⊕ τ)) : Prop :=
  (∀ y' : β, .inl y' ∈ S ↔ y' ≠ y) ∧ ∀ v : τ, .inr v ∈ S ↔ v = u

/-- The gate that differs from the hybrid gate of `f` at one pair: `x` is also enabled at
a set that holds every letter of `β` except `y`, and the exception of `y`. -/
def hybAlt (f : β → τ) (y : β) (x : τ) : MonotoneGate (β ⊕ τ) where
  Enabled v S := (hybGate f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)
  mono := fun v _ _ hst h => h.imp ((hybGate f).mono v _ _ hst)
    fun ⟨h1, h2, h3⟩ => ⟨h1, fun y' hy' => hst (h2 y' hy'), hst h3⟩

variable [Fintype β] [Fintype τ]

/-- The hybrid gate is decidable. -/
instance hybGate_decidable (f : β → τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((hybGate f).Enabled v S)
  | .inl _, _ => isTrue trivial
  | .inr x, S => inferInstanceAs (Decidable (.inr x ∈ S ∨ (excGate f).Enabled (.inr x) S ∨
      ∃ y u, u ≠ x ∧ f y ≠ u ∧ .inr u ∈ S ∧ ∀ y' : β, y' ≠ y → .inl y' ∈ S))

/-- The changed hybrid gate is decidable. -/
instance hybAlt_decidable (f : β → τ) (y : β) (x : τ) : ∀ (v : β ⊕ τ) (S : Finset (β ⊕ τ)),
    Decidable ((hybAlt f y x).Enabled v S) := fun v S =>
  inferInstanceAs (Decidable ((hybGate f).Enabled v S ∨
    (v = .inr x ∧ (∀ y' : β, y' ≠ y → .inl y' ∈ S) ∧ .inr (f y) ∈ S)))

omit [Fintype β] [Fintype τ] in
/-- The reachable sets of the hybrid gate are those of the exception gate: a letter `x` of `τ`
comes with every letter `y` of `β` whose exception is not `x`. -/
theorem reachable_hybGate_iff (f : β → τ) (S : Finset (β ⊕ τ)) :
    Reachable (hybGate f).Enabled S ↔
      ∀ x : τ, .inr x ∈ S → ∀ y : β, f y ≠ x → .inl y ∈ S := by
  constructor
  · intro h
    induction h with
    | empty => exact fun x hx => absurd hx (Finset.notMem_empty _)
    | @insert s z _ hz hen ih =>
      intro x hx y hy
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · rcases hen with h | (h | ⟨u, u', huu, -, -, hu, hu'⟩) | ⟨y0, u, -, hfu, hu, h0⟩
        · exact absurd h hz
        · exact Finset.mem_insert_of_mem (h y hy)
        · by_cases hfu : f y = u
          · exact Finset.mem_insert_of_mem (ih u' hu' y fun h => huu (hfu.symm.trans h))
          · exact Finset.mem_insert_of_mem (ih u hu y hfu)
        · by_cases hy0 : y = y0
          · subst hy0
            exact Finset.mem_insert_of_mem (ih u hu y hfu)
          · exact Finset.mem_insert_of_mem (h0 y hy0)
      · exact Finset.mem_insert_of_mem (ih x hx y hy)
  · intro h
    refine reachable_of_imp (fun z S hz => ?_) ((reachable_excGate_iff f S).mpr h)
    cases z with
    | inl _ => trivial
    | inr x => exact .inr (.inl hz)

omit [Fintype β] [Fintype τ] in
/-- The hybrid gate is a poset antimatroid. -/
theorem interClosed_hybGate (f : β → τ) :
    InterClosed (family (monotone_locallyPersistent (hybGate f))) := by
  intro A B hA hB
  have hA : Reachable (hybGate f).Enabled A := hA
  have hB : Reachable (hybGate f).Enabled B := hB
  show Reachable (hybGate f).Enabled (A ∩ B)
  rw [reachable_hybGate_iff] at hA hB ⊢
  intro x hx y hy
  rw [Finset.mem_inter] at hx ⊢
  exact ⟨hA x hx.1 y hy, hB x hx.2 y hy⟩

omit [Fintype τ] in
/-- The changed hybrid gate is not a poset antimatroid. -/
theorem not_interClosed_hybAlt (f : β → τ) {y : β} {x : τ} (hx : f y ≠ x) :
    ¬InterClosed (family (monotone_locallyPersistent (hybAlt f y x))) := by
  intro hi
  have hinv : ∀ S, Reachable (hybAlt f y x).Enabled S → .inr x ∈ S →
      .inl y ∈ S ∨ ∃ u : τ, u ≠ x ∧ .inr u ∈ S := by
    intro S hS
    induction hS with
    | empty => exact fun h => absurd h (Finset.notMem_empty _)
    | @insert s z _ hzs hen ih =>
      intro hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · rcases hen with (h | (h | ⟨u, -, -, hux, -, hu, -⟩) | ⟨-, u, hux, -, hu, -⟩) | ⟨-, -, h⟩
        · exact absurd h hzs
        · exact .inl (Finset.mem_insert_of_mem (h y hx))
        · exact .inr ⟨u, hux, Finset.mem_insert_of_mem hu⟩
        · exact .inr ⟨u, hux, Finset.mem_insert_of_mem hu⟩
        · exact .inr ⟨f y, hx, Finset.mem_insert_of_mem h⟩
      · exact (ih hz).imp Finset.mem_insert_of_mem
          fun ⟨u, hux, hu⟩ => ⟨u, hux, Finset.mem_insert_of_mem hu⟩
  have hL : ∀ T : Finset β, Reachable (hybAlt f y x).Enabled (T.image Sum.inl) := by
    intro T
    have h := reachable_union_enabled (hybAlt f y x) Reachable.empty (T.image Sum.inl)
      fun z hz => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
        exact .inl trivial
    rwa [Finset.empty_union] at h
  have hA0 := hL (Finset.univ.erase y)
  have hA1 : Reachable (hybAlt f y x).Enabled
      (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl)) := by
    refine Reachable.insert hA0 (by simp) (.inl (.inr (.inl (.inl fun y' hy' => ?_))))
    have hne : y' ≠ y := fun h => hy' (h ▸ rfl)
    simp [hne]
  have hA : Reachable (hybAlt f y x).Enabled
      (insert (.inr x) (insert (.inr (f y)) ((Finset.univ.erase y).image Sum.inl))) := by
    refine Reachable.insert hA1 (by simp [Ne.symm hx]) (.inr ⟨rfl, fun y' hy' => ?_, by simp⟩)
    simp [hy']
  have hB0 := hL (Finset.univ.filter fun y' => f y' ≠ x)
  have hB : Reachable (hybAlt f y x).Enabled
      (insert (.inr x) ((Finset.univ.filter fun y' => f y' ≠ x).image Sum.inl)) := by
    refine Reachable.insert hB0 (by simp) (.inl (.inr (.inl (.inl fun y' hy' => ?_))))
    simp [hy']
  have hinter := hi _ _ hA hB
  rcases hinv _ hinter (by simp) with h | ⟨u, hux, hu⟩
  · simp at h
  · simp [hux] at hu

/-- The two gates differ only about `x` at the needle set of `y` under its exception. -/
theorem oracle_hybAlt (f : β → τ) (y : β) (x : τ) (v : β ⊕ τ) (S : Finset (β ⊕ τ))
    (h : oracle (hybAlt f y x) v S ≠ oracle (hybGate f) v S) :
    v = .inr x ∧ HybClass y (f y) S := by
  have key : (hybAlt f y x).Enabled v S ∧ ¬(hybGate f).Enabled v S := by
    by_contra hk
    refine h (decide_eq_decide.mpr ⟨fun ha => ?_, fun hg => .inl hg⟩)
    by_contra hg
    exact hk ⟨ha, hg⟩
  obtain ⟨ha | ⟨rfl, h1, h2⟩, hg⟩ := key
  · exact absurd ha hg
  have hgx : ¬(.inr x ∈ S ∨ ((∀ y' : β, f y' ≠ x → .inl y' ∈ S) ∨
      ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S) ∨
      ∃ y0 u, u ≠ x ∧ f y0 ≠ u ∧ .inr u ∈ S ∧ ∀ y' : β, y' ≠ y0 → .inl y' ∈ S) := hg
  have hxS : (.inr x : β ⊕ τ) ∉ S := fun hxS => hgx (.inl hxS)
  have hy : (.inl y : β ⊕ τ) ∉ S := fun hy => hgx (.inr (.inl (.inl fun y' _ => by
    by_cases h : y' = y
    · exact h ▸ hy
    · exact h1 y' h)))
  refine ⟨rfl, fun y' => ⟨fun hy' h => hy (h ▸ hy'), h1 y'⟩, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · by_contra hne
    have hux : u ≠ x := fun h => hxS (h ▸ hu)
    exact hgx (.inr (.inr ⟨y, u, hux, Ne.symm hne, hu, h1⟩))
  · rintro rfl
    exact h2

/-- Against the hybrid gate of `f`, a deciding algorithm asks every letter `x` other than the
exception of `y` at the needle set of `y` under `f y`. -/
theorem hybHit_of_decides {q : Query (β ⊕ τ) Bool} (hq : Decides q) (f : β → τ) {y : β}
    {x : τ} (hx : f y ≠ x) :
    ∃ r ∈ q.asked (oracle (hybGate f)), r.1 = .inr x ∧ HybClass y (f y) r.2 := by
  by_contra hno
  have hagree : ∀ p ∈ q.asked (oracle (hybGate f)),
      oracle (hybAlt f y x) p.1 p.2 = oracle (hybGate f) p.1 p.2 := by
    intro p hp
    by_contra hne
    obtain ⟨h1, h2⟩ := oracle_hybAlt f y x p.1 p.2 hne
    exact hno ⟨p, hp, h1, h2⟩
  have hrun := (Query.asked_congr q hagree).2
  have hyes : q.run (oracle (hybGate f)) = true := (hq (hybGate f)).mpr (interClosed_hybGate f)
  rw [← hrun] at hyes
  exact not_interClosed_hybAlt f hx ((hq (hybAlt f y x)).mp hyes)

/-! ### Needles and the potential

A query about `x` at the needle set of `y` under `u`, with `x ≠ u`, is one that a deciding
algorithm must ask when `u` is the exception of `y`. -/

/-- The list asks `x` at the needle set of `y` under `u`. -/
def HybHit (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (x u : τ) : Prop :=
  ∃ r ∈ l, r.1 = .inr x ∧ HybClass y u r.2

/-- The query is a needle of `y` under `u`: it asks a letter `x` other than `u` at the needle
set of `y` under `u`. -/
def HybNeedle (r : (β ⊕ τ) × Finset (β ⊕ τ)) (y : β) (u : τ) : Prop :=
  ∃ x : τ, x ≠ u ∧ r.1 = .inr x ∧ HybClass y u r.2

open Classical in
/-- The paid needles of `y` with candidates `c`: at one candidate `u`, the letters `x ≠ u`
that the list asks at the needle set of `y` under `u`; none while two candidates remain. -/
noncomputable def hybPaid (c : Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) :
    Finset τ :=
  Finset.univ.filter fun x => ∃ u, c = {u} ∧ x ≠ u ∧ HybHit l y x u

/-- The potential of `y` with candidates `c`: the candidates beyond one, and the needles
not yet paid. -/
noncomputable def hybRow (c : Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) : ℕ :=
  (c.card - 1) + (Fintype.card τ - 1 - (hybPaid c l y).card)

/-- The potential of a stage: the sum of the potentials of the letters of `β`. -/
noncomputable def hybPot (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) : ℕ :=
  ∑ y, hybRow (C y) l y

omit [DecidableEq β] [Fintype β] in
/-- A letter is paid for `y` when `y` has one candidate `u`, the letter is not `u`, and the list
asks it at the needle set of `y` under `u`. -/
theorem mem_hybPaid {c : Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} {y : β} {x : τ} :
    x ∈ hybPaid c l y ↔ ∃ u, c = {u} ∧ x ≠ u ∧ HybHit l y x u := by
  simp only [hybPaid, Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- The list with one more query hits a needle set when the list does or the new query
does. -/
theorem hybHit_append_iff {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y : β} {x u : τ} :
    HybHit (l ++ [r]) y x u ↔ HybHit l y x u ∨ (r.1 = .inr x ∧ HybClass y u r.2) := by
  constructor
  · rintro ⟨r', hr', h⟩
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact .inl ⟨r', hr', h⟩
    · rw [List.mem_singleton] at hr'
      subst hr'
      exact .inr h
  · rintro (⟨r', hr', h⟩ | h)
    · exact ⟨r', List.mem_append_left _ hr', h⟩
    · exact ⟨r, List.mem_append_right _ (List.mem_singleton_self r), h⟩

omit [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- A set is the needle set of at most one letter under at most one letter. -/
theorem hybClass_unique {S : Finset (β ⊕ τ)} {y y1 : β} {u u1 : τ} (h : HybClass y u S)
    (h1 : HybClass y1 u1 S) : y = y1 ∧ u = u1 := by
  refine ⟨?_, (h1.2 u).mp ((h.2 u).mpr rfl)⟩
  by_contra hne
  exact ((h1.1 y1).mp ((h.1 y1).mpr (Ne.symm hne))) rfl

omit [DecidableEq β] [Fintype β] in
/-- A query that is no needle of `y` under its one candidate leaves the paid needles of `y`
unchanged. -/
theorem hybPaid_append_of_not {c : Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} {y : β} (h : ∀ u, c = {u} → ¬HybNeedle r y u) :
    hybPaid c (l ++ [r]) y = hybPaid c l y := by
  ext x
  rw [mem_hybPaid, mem_hybPaid]
  constructor
  · rintro ⟨u, hc, hxu, hh⟩
    rcases hybHit_append_iff.mp hh with hh | ⟨hr, hcl⟩
    · exact ⟨u, hc, hxu, hh⟩
    · exact absurd ⟨x, hxu, hr, hcl⟩ (h u hc)
  · rintro ⟨u, hc, hxu, hh⟩
    exact ⟨u, hc, hxu, hybHit_append_iff.mpr (.inl hh)⟩

omit [DecidableEq β] [Fintype β] in
/-- One more query pays at most one needle. -/
theorem card_hybPaid_append_le (c : Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β)
    (x : τ) (S : Finset (β ⊕ τ)) :
    (hybPaid c (l ++ [(.inr x, S)]) y).card ≤ (hybPaid c l y).card + 1 := by
  have hsub : hybPaid c (l ++ [(.inr x, S)]) y ⊆ insert x (hybPaid c l y) := by
    intro z hz
    obtain ⟨u, hc, hzu, hh⟩ := mem_hybPaid.mp hz
    rcases hybHit_append_iff.mp hh with hh | ⟨hr, -⟩
    · exact Finset.mem_insert_of_mem (mem_hybPaid.mpr ⟨u, hc, hzu, hh⟩)
    · rw [← Sum.inr.inj hr]
      exact Finset.mem_insert_self x _
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

omit [DecidableEq β] [Fintype β] in
/-- Without a hit under the one candidate, nothing is paid. -/
theorem hybPaid_eq_empty {c : Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))} {y : β}
    (h : ∀ u, c = {u} → ∀ x, x ≠ u → ¬HybHit l y x u) : hybPaid c l y = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨u, hc, hxu, hh⟩ := mem_hybPaid.mp hx
    exact h u hc x hxu hh

/-- When the candidates and the paid needles change only at the letter `y0`, the potential
drops at most as much as the potential of `y0`. -/
theorem hybPot_le_of_local {B : ℕ} {C D : β → Finset τ}
    {l l2 : List ((β ⊕ τ) × Finset (β ⊕ τ))} (y0 : β) (hC : ∀ y, y ≠ y0 → D y = C y)
    (hl : ∀ y, y ≠ y0 → hybPaid (C y) l2 y = hybPaid (C y) l y)
    (h : hybRow (C y0) l y0 ≤ hybRow (D y0) l2 y0 + B) :
    hybPot C l ≤ hybPot D l2 + B := by
  unfold hybPot
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y0),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)]
  have hrest : ∑ y ∈ Finset.univ.erase y0, hybRow (C y) l y =
      ∑ y ∈ Finset.univ.erase y0, hybRow (D y) l2 y :=
    Finset.sum_congr rfl fun y hy => by
      have hy0 := Finset.ne_of_mem_erase hy
      rw [hC y hy0]
      unfold hybRow
      rw [hl y hy0]
  omega

omit [DecidableEq β] in
/-- A query that is no needle leaves the potential unchanged. -/
theorem hybPot_append_of_none {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (h : ∀ y u, ¬HybNeedle r y u) :
    hybPot C (l ++ [r]) = hybPot C l := by
  unfold hybPot hybRow
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hybPaid_append_of_not fun u _ => h y u]

/-! ### Stages and answers of the hybrid adversary -/

/-- A stage of the adversary: nonempty candidates `C y` for the exception of each letter `y`
of `β`; while `y` has two candidates or more, no needle of `y` under a candidate is asked. -/
def HybInv (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) : Prop :=
  (∀ y, (C y).Nonempty) ∧ ∀ y, 1 < (C y).card → ∀ u ∈ C y, ∀ x : τ, x ≠ u → ¬HybHit l y x u

/-- The adversary answers the query `r` at a stage: an answer `b` and smaller candidates that
form a stage with the query recorded, such that every exception function within the new
candidates gives the answer `b`, while the potential drops by at most one. -/
def HybAnswers (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ)))
    (r : (β ⊕ τ) × Finset (β ⊕ τ)) : Prop :=
  ∃ (b : Bool) (D : β → Finset τ), (∀ y, D y ⊆ C y) ∧ HybInv D (l ++ [r]) ∧
    (∀ f : β → τ, (∀ y, f y ∈ D y) → oracle (hybGate f) r.1 r.2 = b) ∧
    hybPot C l ≤ hybPot D (l ++ [r]) + 1

omit [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ] in
/-- Smaller nonempty candidates form a stage with the query recorded when the query is no
needle under a candidate of a letter with two candidates or more. -/
theorem hybInv_step {C D : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : HybInv C l) (hsub : ∀ y, D y ⊆ C y)
    (hne : ∀ y, (D y).Nonempty)
    (hn : ∀ y u, 1 < (D y).card → u ∈ D y → ¬HybNeedle r y u) :
    HybInv D (l ++ [r]) := by
  refine ⟨hne, fun y hy u hu x hxu h => ?_⟩
  rcases hybHit_append_iff.mp h with h | ⟨hr, hcl⟩
  · exact hinv.2 y (lt_of_lt_of_le hy (Finset.card_le_card (hsub y))) u (hsub y hu) x hxu h
  · exact hn y u hy hu ⟨x, hxu, hr, hcl⟩

/-- A query that is no needle is answered by `b` without a change of candidates when every
exception function within the candidates gives `b`. -/
theorem hybAnswers_of_none {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : HybInv C l) (b : Bool)
    (hn : ∀ y u, ¬HybNeedle r y u)
    (horacle : ∀ f : β → τ, (∀ y, f y ∈ C y) → oracle (hybGate f) r.1 r.2 = b) :
    HybAnswers C l r := by
  refine ⟨b, C, fun y => subset_rfl, hybInv_step hinv (fun y => subset_rfl) hinv.1
    fun y u _ _ => hn y u, horacle, ?_⟩
  rw [hybPot_append_of_none hn]
  exact Nat.le_add_right _ _

/-- A query whose needles all concern the letter `y0` is answered by `b` with new candidates
`c` for `y0` when it is no needle under a candidate in `c` while two remain, every exception
function within the candidates and `c` gives `b`, and the potential of `y0` drops by at
most one. -/
theorem hybAnswers_of_local {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : HybInv C l) (y0 : β) (c : Finset τ) (b : Bool)
    (hc : c ⊆ C y0) (hne : c.Nonempty) (hn : ∀ y u, HybNeedle r y u → y = y0)
    (hn0 : ∀ u, 1 < c.card → u ∈ c → ¬HybNeedle r y0 u)
    (horacle : ∀ f : β → τ, f y0 ∈ c → (∀ y, f y ∈ C y) → oracle (hybGate f) r.1 r.2 = b)
    (hrow : hybRow (C y0) l y0 ≤ hybRow c (l ++ [r]) y0 + 1) :
    HybAnswers C l r := by
  have hsub : ∀ y, Function.update C y0 c y ⊆ C y := by
    intro y
    by_cases hy : y = y0
    · subst hy
      rw [Function.update_self]
      exact hc
    · rw [Function.update_of_ne hy]
  refine ⟨b, Function.update C y0 c, hsub,
    hybInv_step hinv hsub (fun y => ?_) (fun y u hy hu => ?_),
    fun f hf => horacle f ?_ fun y => hsub y (hf y), ?_⟩
  · by_cases hy : y = y0
    · subst hy
      rw [Function.update_self]
      exact hne
    · rw [Function.update_of_ne hy]
      exact hinv.1 y
  · intro h
    obtain rfl := hn y u h
    rw [Function.update_self] at hy hu
    exact hn0 u hy hu h
  · have h := hf y0
    rwa [Function.update_self] at h
  · refine hybPot_le_of_local y0 (fun y hy => Function.update_of_ne hy _ _)
      (fun y hy => hybPaid_append_of_not fun u _ h => hy (hn y u h)) ?_
    rw [Function.update_self]
    exact hrow

omit [DecidableEq β] [Fintype β] in
/-- **The closing step.** Removing a candidate `e` of `y0` that is not its only one, by a query
that is no needle under a remaining candidate, lowers the potential of `y0` by at most one:
a letter that keeps one candidate has no paid needle, by the stage. -/
theorem hybRow_erase {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    {r : (β ⊕ τ) × Finset (β ⊕ τ)} (hinv : HybInv C l) {y0 : β} {e : τ} (hC : C y0 ≠ {e})
    (hn : ∀ u ∈ (C y0).erase e, ¬HybNeedle r y0 u) :
    hybRow (C y0) l y0 ≤ hybRow ((C y0).erase e) (l ++ [r]) y0 + 1 := by
  by_cases hop : 1 < (C y0).card
  · have h0 : hybPaid (C y0) l y0 = ∅ := hybPaid_eq_empty fun u hu => absurd hop (by
      rw [hu, Finset.card_singleton]
      exact lt_irrefl 1)
    have h1 : hybPaid ((C y0).erase e) (l ++ [r]) y0 = ∅ :=
      hybPaid_eq_empty fun u hu x hxu hh => by
        have hum : u ∈ (C y0).erase e := hu ▸ Finset.mem_singleton_self u
        rcases hybHit_append_iff.mp hh with hh | ⟨hr, hcl⟩
        · exact hinv.2 y0 hop u (Finset.mem_of_mem_erase hum) x hxu hh
        · exact hn u hum ⟨x, hxu, hr, hcl⟩
    have hcard : (C y0).card - 1 ≤ ((C y0).erase e).card := Finset.pred_card_le_card_erase
    unfold hybRow
    rw [h0, h1, Finset.card_empty]
    omega
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      (le_antisymm (not_lt.mp hop) (Finset.card_pos.mpr (hinv.1 y0)))
    have hwe : e ∉ C y0 := by
      rw [hw, Finset.mem_singleton]
      rintro rfl
      exact hC hw
    have herase : (C y0).erase e = C y0 := Finset.erase_eq_of_notMem hwe
    rw [herase]
    rw [herase] at hn
    unfold hybRow
    rw [hybPaid_append_of_not fun u hu => hn u (by rw [hu]; exact Finset.mem_singleton_self u)]
    omega

omit [DecidableEq β] [Fintype β] in
/-- One more query about a letter of `τ` lowers the potential of a letter by at most one. -/
theorem hybRow_record (c : Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))) (y : β) (x : τ)
    (S : Finset (β ⊕ τ)) : hybRow c l y ≤ hybRow c (l ++ [(.inr x, S)]) y + 1 := by
  have := card_hybPaid_append_le c l y x S
  unfold hybRow
  omega

/-- At the needle set of `y0` under `u0 ≠ x`, the hybrid gate enables `x` exactly when `u0` is
not the exception of `y0`. -/
theorem oracle_hybGate_class (f : β → τ) {x u0 : τ} {y0 : β} {S : Finset (β ⊕ τ)}
    (hcl : HybClass y0 u0 S) (hux : u0 ≠ x) :
    oracle (hybGate f) (.inr x) S = decide (f y0 ≠ u0) := by
  refine decide_eq_decide.mpr ⟨?_, fun h => .inr (.inr ⟨y0, u0, hux, h, (hcl.2 u0).mpr rfl,
    fun y' hy' => (hcl.1 y').mpr hy'⟩)⟩
  rintro (h | (h | ⟨u, u1, huu, -, -, hu, hu1⟩) | ⟨y1, u1, -, hfu, hu, h1⟩)
  · exact absurd ((hcl.2 x).mp h).symm hux
  · intro he
    exact (hcl.1 y0).mp (h y0 (he ▸ hux)) rfl
  · exact absurd (((hcl.2 u).mp hu).trans ((hcl.2 u1).mp hu1).symm) huu
  · obtain rfl : u1 = u0 := (hcl.2 u1).mp hu
    obtain rfl : y1 = y0 := by
      by_contra hne
      exact (hcl.1 y0).mp (h1 y0 (Ne.symm hne)) rfl
    exact hfu

/-- Away from itself, the threshold and the needle sets, the hybrid gate enables `x` exactly
by the lower condition. -/
theorem oracle_hybGate_inr (f : β → τ) {x : τ} {S : Finset (β ⊕ τ)} (hxS : (.inr x : β ⊕ τ) ∉ S)
    (hth : ¬∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S)
    (hcl : ¬∃ y u, HybClass y u S) :
    oracle (hybGate f) (.inr x) S = decide (∀ y : β, f y ≠ x → .inl y ∈ S) := by
  refine decide_eq_decide.mpr ⟨?_, fun h => .inr (.inl (.inl h))⟩
  rintro (h | (h | h) | ⟨y1, u1, hux, -, hu, h1⟩)
  · exact absurd h hxS
  · exact h
  · exact absurd h hth
  · intro y _
    by_cases hy : y = y1
    · subst hy
      by_contra hyS
      refine hcl ⟨y, u1, fun y' => ⟨fun hy' he => hyS (he ▸ hy'), h1 y'⟩, fun v => ⟨?_, ?_⟩⟩
      · intro hv
        by_contra hne
        exact hth ⟨v, u1, hne, fun he => hxS (he ▸ hv), hux, hv, hu⟩
      · rintro rfl
        exact hu
    · exact h1 y hy

/-- **The answer at a needle set.** A query about `x` at the needle set of `y0` under `u0` is
answered `false` when `u0` is the only candidate for `y0`; otherwise it is answered `true`
and `u0` stops being a candidate. -/
theorem hybAnswers_class {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (hinv : HybInv C l) {x u0 : τ} {S : Finset (β ⊕ τ)} {y0 : β}
    (hxS : (.inr x : β ⊕ τ) ∉ S) (hcl : HybClass y0 u0 S) :
    HybAnswers C l (.inr x, S) := by
  have hux : u0 ≠ x := fun h => hxS (h ▸ (hcl.2 u0).mpr rfl)
  have hn : ∀ y u, HybNeedle (.inr x, S) y u → y = y0 ∧ u = u0 :=
    fun y u ⟨_, _, _, h⟩ => hybClass_unique h hcl
  by_cases h0 : C y0 = {u0}
  · refine hybAnswers_of_local hinv y0 (C y0) false subset_rfl (hinv.1 y0)
      (fun y u h => (hn y u h).1)
      (fun u h1 _ => absurd h1 (by rw [h0, Finset.card_singleton]; exact lt_irrefl 1))
      (fun f hf _ => ?_) (hybRow_record _ _ _ _ _)
    show oracle (hybGate f) (.inr x) S = false
    rw [oracle_hybGate_class f hcl hux]
    rw [h0] at hf
    exact decide_eq_false fun h => h (Finset.mem_singleton.mp hf)
  · have hne : ((C y0).erase u0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff, not_or]
      exact ⟨Finset.nonempty_iff_ne_empty.mp (hinv.1 y0), h0⟩
    have hn0 : ∀ u ∈ (C y0).erase u0, ¬HybNeedle (.inr x, S) y0 u := fun u hu h => by
      obtain ⟨-, rfl⟩ := hn y0 u h
      exact Finset.notMem_erase u _ hu
    refine hybAnswers_of_local hinv y0 ((C y0).erase u0) true (Finset.erase_subset _ _) hne
      (fun y u h => (hn y u h).1) (fun u _ hu => hn0 u hu) (fun f hf _ => ?_)
      (hybRow_erase hinv h0 hn0)
    show oracle (hybGate f) (.inr x) S = true
    rw [oracle_hybGate_class f hcl hux]
    exact decide_eq_true (Finset.ne_of_mem_erase hf)

/-- **The answer by the lower condition.** A query about `x` away from itself, the threshold
and the needle sets, that misses a letter `y0` of `β` with candidates other than `{x}`, is
answered `false`: `x` stops being a candidate for `y0`. -/
theorem hybAnswers_noClass {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (hinv : HybInv C l) {x : τ} {S : Finset (β ⊕ τ)} {y0 : β} (hxS : (.inr x : β ⊕ τ) ∉ S)
    (hth : ¬∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S)
    (hcl : ¬∃ y u, HybClass y u S) (hy0 : (.inl y0 : β ⊕ τ) ∉ S) (hC : C y0 ≠ {x}) :
    HybAnswers C l (.inr x, S) := by
  have hn : ∀ y u, ¬HybNeedle (.inr x, S) y u := fun y u ⟨_, _, _, h⟩ => hcl ⟨y, u, h⟩
  have hne : ((C y0).erase x).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.erase_eq_empty_iff, not_or]
    exact ⟨Finset.nonempty_iff_ne_empty.mp (hinv.1 y0), hC⟩
  refine hybAnswers_of_local hinv y0 ((C y0).erase x) false (Finset.erase_subset _ _) hne
    (fun y u h => absurd h (hn y u)) (fun u _ _ => hn y0 u) (fun f hf _ => ?_)
    (hybRow_erase hinv hC fun u _ => hn y0 u)
  show oracle (hybGate f) (.inr x) S = false
  rw [oracle_hybGate_inr f hxS hth hcl]
  exact decide_eq_false fun h => hy0 (h y0 (Finset.ne_of_mem_erase hf))

/-- **The adversary's answer.** At every stage the adversary answers every query. -/
theorem exists_hybAnswers {C : β → Finset τ} {l : List ((β ⊕ τ) × Finset (β ⊕ τ))}
    (hinv : HybInv C l) (r : (β ⊕ τ) × Finset (β ⊕ τ)) : HybAnswers C l r := by
  obtain ⟨w, S⟩ := r
  cases w with
  | inl b0 =>
    exact hybAnswers_of_none hinv true (fun y u ⟨x, _, hr, _⟩ => nomatch hr)
      fun f _ => decide_eq_true trivial
  | inr x =>
    by_cases hxS : (.inr x : β ⊕ τ) ∈ S
    · refine hybAnswers_of_none hinv true (fun y u ⟨x1, hxu, hr, hc⟩ => ?_)
        fun f _ => decide_eq_true (.inl hxS)
      obtain rfl : x = x1 := Sum.inr.inj hr
      exact hxu ((hc.2 x).mp hxS)
    by_cases hth : ∃ u u' : τ, u ≠ u' ∧ u ≠ x ∧ u' ≠ x ∧ .inr u ∈ S ∧ .inr u' ∈ S
    · refine hybAnswers_of_none hinv true (fun y v ⟨_, _, _, hc⟩ => ?_)
        fun f _ => decide_eq_true (.inr (.inl (.inr hth)))
      obtain ⟨u, u1, huu, -, -, hu, hu1⟩ := hth
      exact huu (((hc.2 u).mp hu).trans ((hc.2 u1).mp hu1).symm)
    by_cases hcls : ∃ y u, HybClass y u S
    · obtain ⟨y0, u0, hcl⟩ := hcls
      exact hybAnswers_class hinv hxS hcl
    have hn : ∀ y u, ¬HybNeedle (.inr x, S) y u := fun y u ⟨_, _, _, h⟩ => hcls ⟨y, u, h⟩
    by_cases hA : ∀ y, (.inl y : β ⊕ τ) ∉ S → C y = {x}
    · refine hybAnswers_of_none hinv true hn fun f hf => ?_
      show oracle (hybGate f) (.inr x) S = true
      rw [oracle_hybGate_inr f hxS hth hcls]
      refine decide_eq_true fun y hy => ?_
      by_contra hyS
      have h := hf y
      rw [hA y hyS, Finset.mem_singleton] at h
      exact hy h
    · push Not at hA
      obtain ⟨y0, hy0, hC⟩ := hA
      exact hybAnswers_noClass hinv hxS hth hcls hy0 hC

/-- **The adversary bound.** From a stage, against the hybrid gate of some exception function
within the candidates, either the algorithm misses a required needle or it asks at least the
potential of the stage. -/
theorem hyb_adversary (q : Query (β ⊕ τ) Bool) :
    ∀ (C : β → Finset τ) (l : List ((β ⊕ τ) × Finset (β ⊕ τ))), HybInv C l →
      ∃ f : β → τ, (∀ y, f y ∈ C y) ∧
        ((∀ y x, f y ≠ x → HybHit (l ++ q.asked (oracle (hybGate f))) y x (f y)) →
          hybPot C l ≤ q.cost (oracle (hybGate f))) := by
  induction q with
  | done b =>
    intro C l hinv
    choose g hg using hinv.1
    by_cases hop : ∃ y, 1 < (C y).card
    · obtain ⟨y0, hy0⟩ := hop
      obtain ⟨v, hv, x, hx, hvx⟩ := Finset.one_lt_card.mp hy0
      refine ⟨Function.update g y0 v, fun y => ?_, fun hhit => ?_⟩
      · by_cases hy : y = y0
        · subst hy
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne hy]
          exact hg y
      · have h := hhit y0 x (by rw [Function.update_self]; exact hvx)
        rw [Function.update_self] at h
        simp only [Query.asked, List.append_nil] at h
        exact absurd h (hinv.2 y0 hy0 v hv x (Ne.symm hvx))
    · push Not at hop
      have hCg : ∀ y, C y = {g y} := fun y => by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
          (le_antisymm (hop y) (Finset.card_pos.mpr ⟨g y, hg y⟩))
        have h := hg y
        rw [ha, Finset.mem_singleton] at h
        rw [ha, h]
      refine ⟨g, hg, fun hhit => ?_⟩
      rw [Query.cost_done, Nat.le_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hpaid : hybPaid (C y) l y = Finset.univ.erase (g y) := by
        ext x
        rw [mem_hybPaid, Finset.mem_erase]
        constructor
        · rintro ⟨u, hu, hxu, -⟩
          rw [hCg y, Finset.singleton_inj] at hu
          exact ⟨hu ▸ hxu, Finset.mem_univ x⟩
        · rintro ⟨hx, -⟩
          have h2 := hhit y x (Ne.symm hx)
          simp only [Query.asked, List.append_nil] at h2
          exact ⟨g y, hCg y, hx, h2⟩
      unfold hybRow
      rw [hpaid, hCg y, Finset.card_singleton, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      omega
  | ask w S next ih =>
    intro C l hinv
    obtain ⟨b, D, hsub, hinv2, horacle, hpot⟩ := exists_hybAnswers hinv (w, S)
    obtain ⟨f, hf, himp⟩ := ih b D (l ++ [(w, S)]) hinv2
    refine ⟨f, fun y => hsub y (hf y), fun hhit => ?_⟩
    have hb : oracle (hybGate f) w S = b := horacle f hf
    have hasked : (Query.ask w S next).asked (oracle (hybGate f)) =
        (w, S) :: (next b).asked (oracle (hybGate f)) := by
      simp only [Query.asked, hb]
    have h := himp fun y x hx => by
      have h1 := hhit y x hx
      rwa [hasked, ← List.singleton_append, ← List.append_assoc] at h1
    rw [Query.cost_ask, hb]
    omega

omit [DecidableEq β] [DecidableEq τ] [Fintype β] in
/-- All letters of `τ` as candidates for every letter of `β`, before any query, form a
stage. -/
theorem hybInv_init [Nonempty τ] : HybInv (fun _ : β => (Finset.univ : Finset τ)) [] :=
  ⟨fun _ => Finset.univ_nonempty, fun _ _ _ _ _ _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil⟩

omit [DecidableEq β] in
/-- The potential of the initial stage is the bound of the main theorem. -/
theorem hybPot_init :
    hybPot (fun _ : β => (Finset.univ : Finset τ)) [] =
      2 * Fintype.card β * (Fintype.card τ - 1) := by
  have hrow : ∀ y : β, hybRow (Finset.univ : Finset τ) [] y =
      2 * (Fintype.card τ - 1) := by
    intro y
    unfold hybRow
    rw [hybPaid_eq_empty fun _ _ _ _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil,
      Finset.card_empty, Finset.card_univ]
    omega
  unfold hybPot
  rw [Finset.sum_congr rfl fun y _ => hrow y, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  ring

/-- **The hybrid lower bound.** A deciding algorithm asks, against the hybrid gate of some
`f`, at least `2 (card β) (card τ - 1)` queries. -/
theorem cost_ge_of_decides_hybrid [Nonempty τ] {q : Query (β ⊕ τ) Bool} (hq : Decides q) :
    ∃ f : β → τ, 2 * Fintype.card β * (Fintype.card τ - 1) ≤ q.cost (oracle (hybGate f)) := by
  obtain ⟨f, -, himp⟩ := hyb_adversary q _ [] (hybInv_init (β := β))
  refine ⟨f, hybPot_init.symm.le.trans (himp fun y x hx => ?_)⟩
  rw [List.nil_append]
  exact hybHit_of_decides hq f hx

end Hybrid

/-- The alphabet of `exists_cost_ge_hybrid` has `n` letters. -/
theorem card_alphabet_hybrid (n : ℕ) : Fintype.card (Fin (n / 2) ⊕ Fin (n - n / 2)) = n := by
  have := Nat.div_le_self n 2
  simp
  omega

/-- The hybrid bound in closed form. -/
theorem hybrid_bound (n : ℕ) : n / 2 * (n - n / 2 - 1) = (n - 1) ^ 2 / 4 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : 2 * m / 2 = m := by omega
    have h2 : 2 * m - m - 1 = m - 1 := by omega
    rw [h1, h2]
    rcases m with _ | k
    · rfl
    · rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 by ring, Nat.add_sub_cancel]
      omega
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m - 1 = m := by omega
    rw [h1, h2, Nat.add_sub_cancel, show (2 * m) ^ 2 = 4 * (m * m) by ring]
    omega

/-- **The linear-deficit lower bound.** On `n ≥ 1` letters a deciding algorithm asks at least
`2 ⌊(n - 1)² / 4⌋` queries against some gate: `n² / 2 - n` for even `n`. -/
theorem exists_cost_ge_hybrid (n : ℕ) (hn : 1 ≤ n)
    {q : Query (Fin (n / 2) ⊕ Fin (n - n / 2)) Bool} (hq : Decides q) :
    ∃ (G : MonotoneGate (Fin (n / 2) ⊕ Fin (n - n / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      2 * ((n - 1) ^ 2 / 4) ≤ q.cost (oracle G) := by
  have : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hf⟩ := cost_ge_of_decides_hybrid hq
  refine ⟨hybGate f, hybGate_decidable f, ?_⟩
  rw [Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc, hybrid_bound] at hf
  exact hf

/-! ## Decided rows -/

section Rows

/-- **The chain passes**, with 18 queries. -/
theorem chain_row :
    (recognize (List.finRange 3)).run (oracle chainGate) = true ∧
      (recognize (List.finRange 3)).cost (oracle chainGate) = 18 := by
  decide

/-- **The disjunction fails.** -/
theorem or_row : (recognize (List.finRange 4)).run (oracle orGate) = false := by
  decide

/-- **The gate of `three` fails.** -/
theorem three_row : (recognize (List.finRange 3)).run (oracle threeGate) = false := by
  decide

/-- **The adversary's pair.** On two free letters and one dependent letter the reference
gate passes and the changed gate fails; the test asks 16 and 12 queries, and the lower
bound for this alphabet is one query. -/
theorem adversary_row :
    (recognize [.inl 0, .inl 1, .inr 0]).run (oracle (base (Fin 2) (Fin 1))) = true ∧
      (recognize [.inl 0, .inl 1, .inr 0]).cost (oracle (base (Fin 2) (Fin 1))) = 16 ∧
      (recognize [.inl 0, .inl 1, .inr 0]).run (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) =
        false ∧
      (recognize [.inl 0, .inl 1, .inr 0]).cost (oracle (alt (0 : Fin 1) (0 : Fin 2) 1)) =
        12 := by
  decide

end Rows

end Minerva.Order.PosetRecognitionQueries

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.run_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.run_bind

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.asked_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.asked_bind

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.cost_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.cost_bind

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.asked_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.asked_congr

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_base_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_base_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.interClosed_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.interClosed_base

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_alt

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_cost_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_cost_ge

/-- info: 'Minerva.Order.PosetRecognitionQueries.card_alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.card_alphabet

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.cost_done' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.cost_done

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.cost_ask' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.cost_ask

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.run_tabulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.run_tabulate

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.cost_tabulate_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.cost_tabulate_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.run_allOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.run_allOf

/-- info: 'Minerva.Order.PosetRecognitionQueries.Query.cost_allOf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.Query.cost_allOf_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_pass_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_pass_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_quiet_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_quiet_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.mem_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.mem_pass

/-- info: 'Minerva.Order.PosetRecognitionQueries.subset_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.subset_pass

/-- info: 'Minerva.Order.PosetRecognitionQueries.legalFrom_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.legalFrom_nodup

/-- info: 'Minerva.Order.PosetRecognitionQueries.pass_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.pass_legal

/-- info: 'Minerva.Order.PosetRecognitionQueries.pass_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.pass_complete

/-- info: 'Minerva.Order.PosetRecognitionQueries.run_quiet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.run_quiet

/-- info: 'Minerva.Order.PosetRecognitionQueries.sublist_flatten_replicate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.sublist_flatten_replicate

/-- info: 'Minerva.Order.PosetRecognitionQueries.filter_sublist_filter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.filter_sublist_filter

/-- info: 'Minerva.Order.PosetRecognitionQueries.sweep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.sweep_spec

/-- info: 'Minerva.Order.PosetRecognitionQueries.satPass_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.satPass_subset

/-- info: 'Minerva.Order.PosetRecognitionQueries.satPass_eq_of_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.satPass_eq_of_quiet

/-- info: 'Minerva.Order.PosetRecognitionQueries.recognize_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.recognize_decides

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_recognize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_recognize_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_quadratic

/-- info: 'Minerva.Order.PosetRecognitionQueries.chain_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.chain_row

/-- info: 'Minerva.Order.PosetRecognitionQueries.or_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.or_row

/-- info: 'Minerva.Order.PosetRecognitionQueries.three_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.three_row

/-- info: 'Minerva.Order.PosetRecognitionQueries.adversary_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.adversary_row

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_altFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_altFree

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_altDep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_altDep

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_altFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_altFree

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_altDep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_altDep

/-- info: 'Minerva.Order.PosetRecognitionQueries.card_le_length_of_hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.card_le_length_of_hit

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_hits

/-- info: 'Minerva.Order.PosetRecognitionQueries.region_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.region_disjoint

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_two_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_two_ne

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_sharp

/-- info: 'Minerva.Order.PosetRecognitionQueries.sharp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.sharp_bound

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_cost_ge_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_cost_ge_sharp

/-- info: 'Minerva.Order.PosetRecognitionQueries.mem_of_wordGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.mem_of_wordGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.wordGate_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.wordGate_append_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_of_imp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_of_imp

/-- info: 'Minerva.Order.PosetRecognitionQueries.toFinset_append_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.toFinset_append_singleton

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_wordGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_wordGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_prefix_of_reachable_wordGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_prefix_of_reachable_wordGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.interClosed_wordGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.interClosed_wordGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_forkGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_forkGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.extendsStage_wordGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.extendsStage_wordGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.extendsStage_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.extendsStage_of_subset

/-- info: 'Minerva.Order.PosetRecognitionQueries.nodup_append_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.nodup_append_singleton

/-- info: 'Minerva.Order.PosetRecognitionQueries.eq_of_isPrefix_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.eq_of_isPrefix_of_subset

/-- info: 'Minerva.Order.PosetRecognitionQueries.extendsStage_of_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.extendsStage_of_append

/-- info: 'Minerva.Order.PosetRecognitionQueries.extendsStage_forkGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.extendsStage_forkGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_wordGate_of_leastGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_wordGate_of_leastGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_answer

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_fork

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_stageBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_stageBound

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_certified

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_cost_ge_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_cost_ge_certified

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_excGate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_excGate_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.interClosed_excGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.interClosed_excGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_excAlt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_excAlt

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_excAlt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_excAlt

/-- info: 'Minerva.Order.PosetRecognitionQueries.excHit_of_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excHit_of_decides

/-- info: 'Minerva.Order.PosetRecognitionQueries.mem_excBets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.mem_excBets

/-- info: 'Minerva.Order.PosetRecognitionQueries.excHit_append_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excHit_append_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.excBets_append_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excBets_append_of_not

/-- info: 'Minerva.Order.PosetRecognitionQueries.card_excBets_append_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.card_excBets_append_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.excBet_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excBet_unique

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_open' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_open

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_singleton

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_congr

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_erase

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_record_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_record_open

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_record

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPot_le_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPot_le_of_local

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPot_append_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPot_append_of_none

/-- info: 'Minerva.Order.PosetRecognitionQueries.excInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excInv_step

/-- info: 'Minerva.Order.PosetRecognitionQueries.excAnswers_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excAnswers_of_none

/-- info: 'Minerva.Order.PosetRecognitionQueries.excAnswers_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excAnswers_of_local

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_excGate_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_excGate_inr

/-- info: 'Minerva.Order.PosetRecognitionQueries.one_lt_card_of_mem_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.one_lt_card_of_mem_ne

/-- info: 'Minerva.Order.PosetRecognitionQueries.excAnswers_noClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excAnswers_noClass

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_class_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_class_pair

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_class_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_class_drop

/-- info: 'Minerva.Order.PosetRecognitionQueries.excPhi_class_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excPhi_class_overflow

/-- info: 'Minerva.Order.PosetRecognitionQueries.excAnswers_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excAnswers_class

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_excAnswers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_excAnswers

/-- info: 'Minerva.Order.PosetRecognitionQueries.exc_adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exc_adversary

/-- info: 'Minerva.Order.PosetRecognitionQueries.excBets_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excBets_nil

/-- info: 'Minerva.Order.PosetRecognitionQueries.excInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.excInv_init

/-- info: 'Minerva.Order.PosetRecognitionQueries.le_excPot_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.le_excPot_init

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_exception' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_exception

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_cost_ge_exception' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_cost_ge_exception

/-- info: 'Minerva.Order.PosetRecognitionQueries.reachable_hybGate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.reachable_hybGate_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.interClosed_hybGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.interClosed_hybGate

/-- info: 'Minerva.Order.PosetRecognitionQueries.not_interClosed_hybAlt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.not_interClosed_hybAlt

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_hybAlt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_hybAlt

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybHit_of_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybHit_of_decides

/-- info: 'Minerva.Order.PosetRecognitionQueries.mem_hybPaid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.mem_hybPaid

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybHit_append_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybHit_append_iff

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybClass_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybClass_unique

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybPaid_append_of_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybPaid_append_of_not

/-- info: 'Minerva.Order.PosetRecognitionQueries.card_hybPaid_append_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.card_hybPaid_append_le

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybPaid_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybPaid_eq_empty

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybPot_le_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybPot_le_of_local

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybPot_append_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybPot_append_of_none

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybInv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybInv_step

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybAnswers_of_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybAnswers_of_none

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybAnswers_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybAnswers_of_local

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybRow_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybRow_erase

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybRow_record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybRow_record

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_hybGate_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_hybGate_class

/-- info: 'Minerva.Order.PosetRecognitionQueries.oracle_hybGate_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.oracle_hybGate_inr

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybAnswers_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybAnswers_class

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybAnswers_noClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybAnswers_noClass

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_hybAnswers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_hybAnswers

/-- info: 'Minerva.Order.PosetRecognitionQueries.hyb_adversary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hyb_adversary

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybInv_init' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybInv_init

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybPot_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybPot_init

/-- info: 'Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_hybrid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.cost_ge_of_decides_hybrid

/-- info: 'Minerva.Order.PosetRecognitionQueries.card_alphabet_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.card_alphabet_hybrid

/-- info: 'Minerva.Order.PosetRecognitionQueries.hybrid_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.hybrid_bound

/-- info: 'Minerva.Order.PosetRecognitionQueries.exists_cost_ge_hybrid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionQueries.exists_cost_ge_hybrid
