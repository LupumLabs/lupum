import Minerva.Order.PosetRecognitionAcceptance

/-!
# Recognition of poset antimatroids from least gates

The question. `PosetRecognitionQueries` and `PosetRecognitionCertificates` bound the queries
an algorithm needs to decide, against every monotone gate on `n` letters, whether the
reachable family is closed under intersection: at least `2 ⌊(n - 1)² / 4⌋` and at most
`n (n + 5) / 2 + ⌊n² / 4⌋`. The lower bounds at one half use gates that answer `true` at sets
outside the family. The least gate of a family enables a letter at a set exactly when the
letter can be added to a reachable subset of the set; its answers are a function of the family.
How many queries are needed when the algorithm need only be right on least gates? This module
proves an upper bound `n (n + 5) / 2` on every oracle, a lower bound `⌊(n + 1)² / 4⌋` for
`n ≥ 6`, and `⌊(n + 1)² / 4⌋ ≤ A₂(n) ≤ 3 n + ⌊(n - 2)² / 4⌋` for `n ≥ 6`, where `A₂(n)` is the
least, over algorithms that decide least gates on `n` letters, of the largest number of queries
on a least YES gate of height at most two.

What the module owns:

* least gates: `IsLeastGate G`, every enabling set of a letter holds a reachable set to which
  the letter can be added; `DecidesLeast q`, `q` is right on every least gate
  (`decidesLeast_of_decides`); `leastOf G`, the least gate with the reachable family of `G`
  (`reachable_leastOf_iff`, `isLeastGate_leastOf`), pointwise below `G`
  (`enabled_of_leastOf`) and equal to `leastGate` of any list of the family's steps
  (`leastOf_enabled_iff_leastGate`); least gates with the same reachable sets are equal
  (`eq_of_isLeastGate`, `isLeastGate_iff_eq_leastOf`), so `DecidesLeast q` decides the family
  of every gate from the oracle of its least gate (`run_leastOf_iff`); on a YES least gate a
  letter is enabled at a set exactly when it is live and its strict predecessors lie inside
  (`enabled_iff_of_isLeastGate`);
* the budget: `rejectAfter B q` runs `q` and answers `false` instead of asking a query beyond
  the `B`-th (`run_rejectAfter`, `cost_rejectAfter`, `cost_rejectAfter_le`); it keeps soundness
  (`rejectAfter_sound`), and a sound algorithm that accepts every YES least gate within `B`
  queries decides least gates under the budget (`decidesLeast_rejectAfter`); a sound branch
  followed by a fallback that decides least gates decides least gates
  (`acceptElse_decidesLeast`);
* the recognizer `leastRecognize`: the sweeps of `peelRecognize`, a peel that asks each
  search question at the big set of all letters without the two letters (`bigPeelOne`,
  `bigPeel`), and the positive answers of the candidate order, stopping at the first refusal
  (`allPositive`, `predChecks`), in `leastCore`; under the budget `n (n + 5) / 2`; the core is
  sound on every gate (`leastCore_sound`), accepts every YES least gate (`run_leastCore`)
  within `n (n + 5) / 2` queries (`cost_leastCore_le`), with the queries of `peelRecognize`
  less its cover zeros (`cost_leastCore_add_card_covers`), and decides least gates
  (`leastCore_decidesLeast`); the recognizer is sound (`leastRecognize_sound`), decides least
  gates (`leastRecognize_decidesLeast`) and asks at most `n (n + 5) / 2` queries against every
  oracle (`cost_leastRecognize_le`, `exists_least_recognizer`); it does not decide every gate
  (`leastRecognize_not_decides`);
* the lower side: `base`, `alt`, `altFree` and `altDep` are least gates (`isLeastGate_base`,
  `isLeastGate_alt`, `isLeastGate_altFree`, `isLeastGate_altDep`), so the sharper bound holds
  for algorithms that decide least gates (`cost_ge_of_decidesLeast_sharp`); `base` is a YES
  gate of height at most two (`heightLE_base`, `yesHeightLE_base`); on `n ≥ 6` letters the
  bound is `⌊(n + 1)² / 4⌋` (`exists_cost_ge_least_sharp`);
* the height-two branch for least gates `leastTwoBranch`: the bottoms at the empty set, the
  tops at the bottoms, each top at the bottoms without one bottom and the tops without
  itself, then each top at its candidate predecessors and the other letters at the live
  letters (`leastTwoVerify`); it is sound on every gate (`leastTwoBranch_sound`), accepts
  every YES least gate of height at most two (`run_leastTwoBranch`) with exactly
  `3 n - 2 b + b t` queries (`cost_leastTwoBranch_eq`), at most `3 n + ⌊(n - 2)² / 4⌋`
  (`height_two_least_count_le`); with `peelRecognize` as the fallback
  (`leastTwoRecognize`) it decides every gate (`leastTwoRecognize_decides`) within that bound
  on those gates (`cost_leastTwoRecognize_le`, `exists_least_height_two_recognizer`); both
  sides on one alphabet of `n ≥ 6` letters (`acceptance_height_two_least`).

Why asking at big sets is sound. The cover certificate of `PosetRecognitionCertificates`
asks, for a cover `y ⋖ x` of the candidate order on the word `L`, that `x` be refused at `L`
without the up-set of `y`. That set lies inside the letters without `x` and `y`, since `x` is
in the up-set of `y`. A letter kept by the big-set peel either was refused at the big set or
lies below a letter kept earlier, and then it is not a cover; so every cover zero follows from
a refused search question by monotonicity, and the positive answers and the last sweep give the
rest of the certificate. The same holds for the height-two branch, whose search set is the
bottoms without `y` and the tops without `x`.

Why a least gate follows the peel. On a YES least gate a letter is enabled at any set exactly
when it is live and its strict predecessors lie inside, so the big set without `y` and the
kept set without `y` get the same answer: `true` exactly when `y` is not a strict
predecessor. The big-set peel then asks the questions of `peel` and gets its answers, and the
joint count of the sweeps and the peel bounds both. The cover zeros are not asked, which
leaves `n (n + 5) / 2`.

Why the budget. On a gate that is not a YES least gate the big-set answers need not agree with
the kept sets, and the joint count fails: on a NO least gate on six letters the core asks 34
queries, one beyond the budget. The budget cuts such runs and answers `false`, which is correct
on a NO least gate, and it never cuts a run on a YES least gate.

Non-claims. `A₂(n)` is not a Lean definition; the two sides are stated separately. The cost of
`leastCore` on gates that are not YES least gates is not bounded here; that a NO least gate on
six letters takes 34 queries of it is a computation, not a Lean statement. Neither
recognizer is certified: the big sets need not be reachable. `leastRecognize` decides least
gates only (`leastRecognize_not_decides`). The lower bound is proved at the reference gate
only, and for `n ≥ 6`. Nothing is stated about the membership oracle, about height three or
more on least gates, or about the gap between `⌊(n + 1)² / 4⌋` and `n (n + 5) / 2`. No bound
below one half of `n²`, asymptotic or exact, is formalized for least gates: the upper bound
here is `n (n + 5) / 2`, one half of `n²` to leading order. The two sides of the sandwich are
stated on `Fin (n - n / 2) ⊕ Fin (n / 2)`, not on the alphabet of `acceptance_height_two`.

Citations. The least gate as the family-determined oracle, its YES characterization and the
transfer of the sharper bound follow the literature review of the recognition question; the
big-set recognizer, the height-two branch and their counts are paper arguments, replicated by
exhaustive computation on every antimatroid with at most six letters.
-/

namespace Minerva.Order.PosetRecognitionLeast

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion
open Minerva.Order.PosetRecognition Minerva.Order.PosetRecognitionQueries
  Minerva.Order.PosetRecognitionCertificates Minerva.Order.PosetRecognitionAcceptance
open scoped List

/-! ## Least gates -/

section Least

variable {α : Type*} [DecidableEq α]

/-- **A least gate.** Whenever `G` enables `x` at `S`, some reachable `R ⊆ S` without `x`
stays reachable with `x`: the gate enables a letter only where the family forces it. The
converse holds for every monotone gate (`enabled_of_leastOf`). -/
def IsLeastGate (G : MonotoneGate α) : Prop :=
  ∀ x S, G.Enabled x S →
    ∃ R ⊆ S, x ∉ R ∧ Reachable G.Enabled R ∧ Reachable G.Enabled (insert x R)

/-- **Deciding on least gates.** Against every least gate, `q` answers whether the reachable
family is closed under intersection. -/
def DecidesLeast (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], IsLeastGate G →
    (q.run (oracle G) = true ↔ InterClosed (family (monotone_locallyPersistent G)))

/-- An algorithm that decides every monotone gate decides least gates. -/
theorem decidesLeast_of_decides {q : Query α Bool} (hq : Decides q) : DecidesLeast q :=
  fun G _ _ => hq G

/-- **The least gate of a family.** `leastOf G` enables `x` at `S` when some reachable set
of `G` inside `S` and without `x` stays reachable with `x`. -/
def leastOf (G : MonotoneGate α) : MonotoneGate α where
  Enabled x S := ∃ R ⊆ S, x ∉ R ∧ Reachable G.Enabled R ∧ Reachable G.Enabled (insert x R)
  mono := fun _ _ _ hst ⟨R, hR, hx, h1, h2⟩ => ⟨R, hR.trans hst, hx, h1, h2⟩

/-- On a finite alphabet the least gate of a gate with decidable enabling is decidable. -/
instance leastOf_decidable [Fintype α] (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] :
    ∀ x S, Decidable ((leastOf G).Enabled x S) := fun x S =>
  decidable_of_iff
    (∃ R ∈ S.powerset, x ∉ R ∧ Reachable G.Enabled R ∧ Reachable G.Enabled (insert x R))
    (by simp only [Finset.mem_powerset]; rfl)

/-- `leastOf G` is `leastGate` of any list of the steps of the family of `G`: the pairs
`(x, R)` with `R` reachable, `x ∉ R` and `insert x R` reachable. -/
theorem leastOf_enabled_iff_leastGate (G : MonotoneGate α) (pos : List (α × Finset α))
    (hpos : ∀ p, p ∈ pos ↔
      p.1 ∉ p.2 ∧ Reachable G.Enabled p.2 ∧ Reachable G.Enabled (insert p.1 p.2))
    (x : α) (S : Finset α) : (leastOf G).Enabled x S ↔ (leastGate pos).Enabled x S :=
  ⟨fun ⟨R, hR, h⟩ => ⟨R, (hpos (x, R)).mpr h, hR⟩,
    fun ⟨T, hT, hTS⟩ => ⟨T, hTS, (hpos (x, T)).mp hT⟩⟩

/-- **Every monotone gate is at least the least gate of its family.** -/
theorem enabled_of_leastOf (G : MonotoneGate α) {x : α} {S : Finset α}
    (h : (leastOf G).Enabled x S) : G.Enabled x S := by
  obtain ⟨R, hRS, hxR, hR, hxR₂⟩ := h
  exact G.mono x R S hRS ((enabled_iff (monotone_locallyPersistent G) hR hxR).mpr hxR₂)

/-- The least gate of a family has that family. -/
theorem reachable_leastOf_iff (G : MonotoneGate α) (S : Finset α) :
    Reachable (leastOf G).Enabled S ↔ Reachable G.Enabled S := by
  constructor
  · intro h
    induction h with
    | empty => exact Reachable.empty
    | insert _ hx hen ih => exact Reachable.insert ih hx (enabled_of_leastOf G hen)
  · intro h
    induction h with
    | empty => exact Reachable.empty
    | @insert s x hs hx hen ih =>
      exact Reachable.insert ih hx ⟨s, subset_rfl, hx, hs, Reachable.insert hs hx hen⟩

/-- The least gate of a family is a least gate. -/
theorem isLeastGate_leastOf (G : MonotoneGate α) : IsLeastGate (leastOf G) := by
  rintro x S ⟨R, hRS, hxR, hR, hxR₂⟩
  exact ⟨R, hRS, hxR, (reachable_leastOf_iff G R).mpr hR,
    (reachable_leastOf_iff G (insert x R)).mpr hxR₂⟩

/-- A least gate enables a letter wherever a gate with the same reachable sets does. -/
private theorem enabled_of_isLeastGate_of_reachable_iff {G G₂ : MonotoneGate α}
    (hG : IsLeastGate G) (h : ∀ S, Reachable G.Enabled S ↔ Reachable G₂.Enabled S) {x : α}
    {S : Finset α} (hen : G.Enabled x S) : G₂.Enabled x S := by
  obtain ⟨R, hRS, hxR, hR, hxR₂⟩ := hG x S hen
  exact enabled_of_leastOf G₂ ⟨R, hRS, hxR, (h R).mp hR, (h (insert x R)).mp hxR₂⟩

/-- **Least gates are determined by their families.** Two least gates with the same
reachable sets are equal. -/
theorem eq_of_isLeastGate {G G' : MonotoneGate α} (hG : IsLeastGate G) (hG' : IsLeastGate G')
    (h : ∀ S, Reachable G.Enabled S ↔ Reachable G'.Enabled S) : G = G' := by
  have key : G.Enabled = G'.Enabled := funext fun x => funext fun S => propext
    ⟨enabled_of_isLeastGate_of_reachable_iff hG h,
      enabled_of_isLeastGate_of_reachable_iff hG' fun S => (h S).symm⟩
  obtain ⟨E, hE⟩ := G
  obtain ⟨E₂, hE₂⟩ := G'
  simp only at key
  subst key
  rfl

/-- A gate is a least gate exactly when it is the least gate of its own family. -/
theorem isLeastGate_iff_eq_leastOf (G : MonotoneGate α) : IsLeastGate G ↔ G = leastOf G :=
  ⟨fun hG => eq_of_isLeastGate hG (isLeastGate_leastOf G) fun S =>
      (reachable_leastOf_iff G S).symm,
    fun h => by rw [h]; exact isLeastGate_leastOf G⟩

/-- **The family-determined reading.** An algorithm that decides least gates decides the
family of every gate from the oracle of its least gate. -/
theorem run_leastOf_iff [Fintype α] {q : Query α Bool} (hq : DecidesLeast q)
    (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] :
    q.run (oracle (leastOf G)) = true ↔ InterClosed (family (monotone_locallyPersistent G)) := by
  rw [hq (leastOf G) (isLeastGate_leastOf G)]
  simp only [InterClosed, family_feasible, reachable_leastOf_iff]

/-- **The least gate on a YES family.** On a least gate whose family is closed under
intersection, a letter is enabled at a set exactly when it is live and its strict
predecessors lie inside the set. -/
theorem enabled_iff_of_isLeastGate [Fintype α] {G : MonotoneGate α}
    [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G)
    (hi : InterClosed (family (monotone_locallyPersistent G))) (x : α) (S : Finset α) :
    G.Enabled x S ↔ x ∈ sat G ∅ ∧ predSet (sat G ∅) (strictNeeds G) x ⊆ S := by
  have hlp := monotone_locallyPersistent G
  constructor
  · intro hen
    obtain ⟨R, hRS, hxR, hR, hxR₂⟩ := hG x S hen
    refine ⟨(live_iff_mem_sat G x).mp ⟨R, hR, hxR, (enabled_iff hlp hR hxR).mpr hxR₂⟩,
      fun e he => ?_⟩
    obtain ⟨-, hne, hneeds⟩ := mem_predSet.mp he
    exact hRS ((Finset.mem_insert.mp ((mem_needs_iff G x e).mp hneeds _ hxR₂
      (Finset.mem_insert_self x R))).resolve_left hne)
  · rintro ⟨hx, hsub⟩
    have hso : StrictOrderOn (sat G ∅) (strictNeeds G) := strictOrderOn_needs G fun _ _ _ _ =>
      Iff.rfl
    have hreach := reachable_iff_isDown_needs G hi (lt := strictNeeds G) fun _ _ _ _ => Iff.rfl
    have hP := (hreach _).mpr (isDown_predSet hso hx)
    have hxP : x ∉ predSet (sat G ∅) (strictNeeds G) x := fun h =>
      (mem_predSet.mp h).2.1 rfl
    exact G.mono x _ S hsub
      ((enabled_iff hlp hP hxP).mpr ((hreach _).mpr (isDown_insert_predSet hso hx)))

end Least

/-! ## A budget of queries -/

section Budget

variable {α : Type*}

/-- **A budget.** Run `q`, but answer `false` instead of asking a query beyond the `B`-th. -/
def rejectAfter : ℕ → Query α Bool → Query α Bool
  | _, .done b => .done b
  | 0, .ask _ _ _ => .done false
  | B + 1, .ask x S next => .ask x S fun a => rejectAfter B (next a)

/-- Under the budget the answer is that of `q` when `q` asks at most `B` queries, and `false`
otherwise. -/
theorem run_rejectAfter (o : α → Finset α → Bool) :
    ∀ (B : ℕ) (q : Query α Bool),
      (rejectAfter B q).run o = (decide (q.cost o ≤ B) && q.run o) := by
  intro B q
  induction q generalizing B with
  | done b => simp [rejectAfter, Query.run, Query.cost_done]
  | ask x S next ih =>
    cases B with
    | zero => simp [rejectAfter, Query.run, Query.cost_ask]
    | succ B =>
      rw [rejectAfter, Query.run, Query.run, Query.cost_ask, ih (o x S) B]
      simp

/-- Under the budget the queries are those of `q`, cut at `B`. -/
theorem cost_rejectAfter (o : α → Finset α → Bool) :
    ∀ (B : ℕ) (q : Query α Bool), (rejectAfter B q).cost o = min (q.cost o) B := by
  intro B q
  induction q generalizing B with
  | done b => simp [rejectAfter, Query.cost_done]
  | ask x S next ih =>
    cases B with
    | zero => simp [rejectAfter, Query.cost_done]
    | succ B =>
      rw [rejectAfter, Query.cost_ask, Query.cost_ask, ih (o x S) B]
      omega

/-- Under the budget at most `B` queries are asked, against every oracle. -/
theorem cost_rejectAfter_le (o : α → Finset α → Bool) (B : ℕ) (q : Query α Bool) :
    (rejectAfter B q).cost o ≤ B := by
  rw [cost_rejectAfter]
  exact min_le_right _ _

variable [DecidableEq α]

/-- The budget keeps soundness: it accepts only when `q` accepts. -/
theorem rejectAfter_sound {q : Query α Bool} (hq : SoundBranch q) (B : ℕ) :
    SoundBranch (rejectAfter B q) := by
  intro G _ h
  rw [run_rejectAfter, Bool.and_eq_true] at h
  exact hq G h.2

/-- **A budget that never cuts a YES least gate.** A sound algorithm that accepts every least
gate with an intersection-closed family within `B` queries decides least gates under the
budget `B`. -/
theorem decidesLeast_rejectAfter {q : Query α Bool} {B : ℕ} (hq : SoundBranch q)
    (hyes : ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], IsLeastGate G →
      InterClosed (family (monotone_locallyPersistent G)) →
        q.run (oracle G) = true ∧ q.cost (oracle G) ≤ B) :
    DecidesLeast (rejectAfter B q) := by
  intro G _ hG
  rw [run_rejectAfter, Bool.and_eq_true, decide_eq_true_iff]
  refine ⟨fun h => hq G h.2, fun hi => ?_⟩
  obtain ⟨h1, h2⟩ := hyes G hG hi
  exact ⟨h2, h1⟩

/-- A sound branch followed by a fallback that decides least gates decides least gates. -/
theorem acceptElse_decidesLeast {branch fallback : Query α Bool} (hb : SoundBranch branch)
    (hf : DecidesLeast fallback) : DecidesLeast (acceptElse branch fallback) := by
  intro G _ hG
  rw [acceptElse, Query.run_bind]
  cases h : branch.run (oracle G)
  · exact hf G hG
  · exact ⟨fun _ => hb G h, fun _ => rfl⟩

end Budget

/-! ## The big-set recognizer -/

section BigSet

variable {α : Type*} [DecidableEq α]

/-- **Peel one letter against big sets.** As `peelOne`: an earlier letter `y`, taken from the
last, that is kept and lies below no kept letter is tested; but `x` is asked at the big set,
the letters of `E` without `x` and `y`. A positive answer drops `y`, a negative one keeps it
for good. -/
def bigPeelOne (E : Finset α) (t : α → Finset α) (x : α) :
    Finset α → Finset α → List α → Query α (Finset α × Finset α)
  | S, M, [] => .done (S, M)
  | S, M, y :: ys =>
    if y ∈ S ∧ ∀ z ∈ S, y ∉ t z then
      .ask x ((E.erase x).erase y) fun b =>
        if b then bigPeelOne E t x (S.erase y) M ys else bigPeelOne E t x S (insert y M) ys
    else bigPeelOne E t x S M ys

/-- **PEEL against big sets.** For each letter of the word, in order, peel it from the letters
before it with `bigPeelOne`. The value is the table of the kept sets. -/
def bigPeel (E : Finset α) : List α → List α → (α → Finset α) → Query α (α → Finset α)
  | _, [], t => .done t
  | pre, x :: rest, t => (bigPeelOne E t x pre.toFinset ∅ pre.reverse).bind fun r =>
      bigPeel E (pre ++ [x]) rest (Function.update t x r.1)

/-- Ask, for each element `i` of the list in order, the letter `x i` at the set `S i`, and stop
with `false` at the first negative answer. True when every answer is positive. -/
def allPositive {ι : Type*} (x : ι → α) (S : ι → Finset α) : List ι → Query α Bool
  | [] => .done true
  | i :: is => .ask (x i) (S i) fun b => if b then allPositive x S is else .done false

/-- The positive answers of the cover certificate: ask every letter of the word at its strict
predecessors, and stop at the first refusal. True when every answer is positive. -/
def predChecks (lt : α → α → Prop) [DecidableRel lt] (w : List α) : Query α Bool :=
  allPositive id (predSet w.toFinset lt) w

/-- **The core of the big-set recognizer.** Sweep a legal word of the live letters, as in
`peelRecognize`; peel each letter against the big sets of the letters of `elems`; reject a
candidate that is not a strict order; ask the positive answers of the candidate. No cover zero
is asked: on an accepted gate each follows from a refused search question. -/
def leastCore (elems : List α) : Query α Bool :=
  (sweeps elems (elems.length + 1) 1 []).bind fun tw =>
    (bigPeel elems.toFinset [] (tw.map Prod.fst) fun _ => ∅).bind fun t =>
      if StrictOrderOn (tw.map Prod.fst).toFinset (below t) then
        predChecks (below t) (tw.map Prod.fst)
      else .done false

/-- **The big-set recognizer.** The core, under the budget `n (n + 5) / 2` for a list of `n`
letters. -/
def leastRecognize (elems : List α) : Query α Bool :=
  rejectAfter (elems.length * (elems.length + 5) / 2) (leastCore elems)

omit [DecidableEq α] in
/-- `allPositive` accepts exactly when every answer is positive. -/
private theorem run_allPositive {ι : Type*} (o : α → Finset α → Bool) (x : ι → α)
    (S : ι → Finset α) :
    ∀ is : List ι, (allPositive x S is).run o = true ↔ ∀ i ∈ is, o (x i) (S i) = true
  | [] => by simp [allPositive, Query.run]
  | i :: is => by
    rw [allPositive, Query.run, List.forall_mem_cons]
    cases o (x i) (S i)
    · simp [Query.run]
    · rw [if_pos rfl, run_allPositive o x S is]
      simp

omit [DecidableEq α] in
/-- `allPositive` asks at most one query per element of the list. -/
private theorem cost_allPositive_le {ι : Type*} (o : α → Finset α → Bool) (x : ι → α)
    (S : ι → Finset α) : ∀ is : List ι, (allPositive x S is).cost o ≤ is.length
  | [] => Nat.zero_le _
  | i :: is => by
    rw [allPositive, Query.cost_ask, List.length_cons]
    cases o (x i) (S i)
    · rw [if_neg Bool.false_ne_true, Query.cost_done]
      omega
    · rw [if_pos rfl]
      exact Nat.succ_le_succ (cost_allPositive_le o x S is)

omit [DecidableEq α] in
/-- When every answer is positive, `allPositive` asks one query per element of the list. -/
private theorem cost_allPositive_of_forall {ι : Type*} (o : α → Finset α → Bool) (x : ι → α)
    (S : ι → Finset α) :
    ∀ is : List ι, (∀ i ∈ is, o (x i) (S i) = true) → (allPositive x S is).cost o = is.length
  | [], _ => rfl
  | i :: is, h => by
    rw [allPositive, Query.cost_ask, h i List.mem_cons_self, if_pos rfl,
      cost_allPositive_of_forall o x S is fun j hj => h j (List.mem_cons_of_mem i hj),
      List.length_cons]

/-- The big-set peel of one letter keeps a subset of the letters it starts from. -/
private theorem bigPeelOne_subset (o : α → Finset α → Bool) (E : Finset α) (t : α → Finset α)
    (x : α) : ∀ (ys : List α) (S M : Finset α), ((bigPeelOne E t x S M ys).run o).1 ⊆ S
  | [], S, M => subset_rfl
  | y :: ys, S, M => by
    rw [bigPeelOne]
    split
    · rw [Query.run]
      cases o x ((E.erase x).erase y)
      · exact bigPeelOne_subset o E t x ys S (insert y M)
      · exact (bigPeelOne_subset o E t x ys (S.erase y) M).trans (Finset.erase_subset y S)
    · exact bigPeelOne_subset o E t x ys S M

/-- **What the big-set peel keeps.** When the letters still to test come in an order in which
none lies in the table of a later one, every kept letter either was refused at its big set or
lies in the table of another kept letter. A letter skipped by the test lies in the table of a
kept letter that was tested before it, and a tested letter that is kept was refused. -/
private theorem bigPeelOne_kept (o : α → Finset α → Bool) (E : Finset α) (t : α → Finset α)
    (x : α) : ∀ (ys : List α) (S M : Finset α), ys.Pairwise (fun a b => a ∉ t b) →
      (∀ y ∈ S, y ∉ ys → o x ((E.erase x).erase y) = false ∨ ∃ z ∈ S, z ∉ ys ∧ y ∈ t z) →
      ∀ y ∈ ((bigPeelOne E t x S M ys).run o).1, o x ((E.erase x).erase y) = false ∨
        ∃ z ∈ ((bigPeelOne E t x S M ys).run o).1, y ∈ t z
  | [], S, M, _, h => by
    intro y hy
    rcases h y hy List.not_mem_nil with h | ⟨z, hz, -, hyz⟩
    · exact .inl h
    · exact .inr ⟨z, hz, hyz⟩
  | y :: ys, S, M, hpw, h => by
    obtain ⟨hyys, hpw₂⟩ := List.pairwise_cons.mp hpw
    have hold : ∀ y₂ ∈ S, y₂ ≠ y → y₂ ∉ ys →
        o x ((E.erase x).erase y₂) = false ∨ ∃ z ∈ S, z ≠ y ∧ z ∉ ys ∧ y₂ ∈ t z := by
      intro y₂ hy₂ hne hy₂ys
      rcases h y₂ hy₂ fun hm => (List.mem_cons.mp hm).elim hne hy₂ys with h1 | ⟨z, hz, hzys, hyz⟩
      · exact .inl h1
      · exact .inr ⟨z, hz, fun hzy => hzys (hzy ▸ List.mem_cons_self),
          fun hm => hzys (List.mem_cons_of_mem y hm), hyz⟩
    rw [bigPeelOne]
    split
    · rw [Query.run]
      cases hb : o x ((E.erase x).erase y)
      · refine bigPeelOne_kept o E t x ys S (insert y M) hpw₂ fun y₂ hy₂ hy₂ys => ?_
        rcases eq_or_ne y₂ y with rfl | hne
        · exact .inl hb
        · rcases hold y₂ hy₂ hne hy₂ys with h1 | ⟨z, hz, -, hzys, hyz⟩
          · exact .inl h1
          · exact .inr ⟨z, hz, hzys, hyz⟩
      · refine bigPeelOne_kept o E t x ys (S.erase y) M hpw₂ fun y₂ hy₂ hy₂ys => ?_
        rcases hold y₂ (Finset.mem_of_mem_erase hy₂) (Finset.mem_erase.mp hy₂).1 hy₂ys with
          h1 | ⟨z, hz, hzy, hzys, hyz⟩
        · exact .inl h1
        · exact .inr ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩, hzys, hyz⟩
    · rename_i htest
      refine bigPeelOne_kept o E t x ys S M hpw₂ fun y₂ hy₂ hy₂ys => ?_
      rcases eq_or_ne y₂ y with rfl | hne
      · have hex : ∃ z ∈ S, y₂ ∈ t z := by
          by_contra hno
          exact htest ⟨hy₂, fun z hz hyz => hno ⟨z, hz, hyz⟩⟩
        obtain ⟨z, hz, hyz⟩ := hex
        exact .inr ⟨z, hz, fun hm => hyys z hm hyz, hyz⟩
      · rcases hold y₂ hy₂ hne hy₂ys with h1 | ⟨z, hz, -, hzys, hyz⟩
        · exact .inl h1
        · exact .inr ⟨z, hz, hzys, hyz⟩

/-- **What the big-set peel keeps, for every letter.** Along the word, the table of each
letter holds earlier letters only, and each of its letters was refused at its big set or lies
in the table of another letter of it. -/
private theorem bigPeel_kept (o : α → Finset α → Bool) (E : Finset α) :
    ∀ (rest pre : List α) (t : α → Finset α), (pre ++ rest).Nodup →
      pre.Pairwise (fun b a => a ∉ t b) → (∀ z ∈ pre, t z ⊆ pre.toFinset) →
      (∀ z ∈ pre, ∀ y ∈ t z, o z ((E.erase z).erase y) = false ∨ ∃ u ∈ t z, y ∈ t u) →
      ∀ x ∈ pre ++ rest, (bigPeel E pre rest t).run o x ⊆ (pre ++ rest).toFinset ∧
        ∀ y ∈ (bigPeel E pre rest t).run o x, o x ((E.erase x).erase y) = false ∨
          ∃ u ∈ (bigPeel E pre rest t).run o x, y ∈ (bigPeel E pre rest t).run o u
  | [], pre, t, _, _, hsub, hkept => by
    simp only [bigPeel, Query.run, List.append_nil]
    exact fun x hx => ⟨hsub x hx, hkept x hx⟩
  | x :: rest, pre, t, hnd, hpw, hsub, hkept => by
    have hxpre : x ∉ pre := fun hm => List.disjoint_of_nodup_append hnd hm List.mem_cons_self
    have hne : ∀ z ∈ pre, z ≠ x := fun z hz hzx => hxpre (hzx ▸ hz)
    set r := (bigPeelOne E t x pre.toFinset ∅ pre.reverse).run o with hr
    have hr1 : r.1 ⊆ pre.toFinset := bigPeelOne_subset o E t x pre.reverse pre.toFinset ∅
    have hrk := bigPeelOne_kept o E t x pre.reverse pre.toFinset ∅
      (List.pairwise_reverse.mpr hpw)
      (fun y hy hyr => absurd (List.mem_reverse.mpr (List.mem_toFinset.mp hy)) hyr)
    rw [← hr] at hrk
    set t₂ := Function.update t x r.1 with ht₂
    have ht₂pre : ∀ z ∈ pre, t₂ z = t z := fun z hz => Function.update_of_ne (hne z hz) _ _
    have hpre : ∀ z ∈ pre.toFinset, z ∈ (pre ++ [x]).toFinset := fun z hz => by
      rw [List.toFinset_append]
      exact Finset.mem_union_left _ hz
    have ih := bigPeel_kept o E rest (pre ++ [x]) t₂ (by simpa using hnd)
      (by
        refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · refine hpw.imp_of_mem fun {b a} hb _ h => ?_
          rw [ht₂pre b hb]
          exact h
        · intro b hb a ha hab
          rw [List.mem_singleton.mp ha, ht₂pre b hb] at hab
          exact hxpre (List.mem_toFinset.mp (hsub b hb hab)))
      (by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · rw [ht₂pre z hz]
          exact (hsub z hz).trans hpre
        · rw [List.mem_singleton.mp hz, ht₂, Function.update_self]
          exact hr1.trans hpre)
      (by
        intro z hz y hy
        rcases List.mem_append.mp hz with hz | hz
        · rw [ht₂pre z hz] at hy ⊢
          rcases hkept z hz y hy with h1 | ⟨u, hu, hyu⟩
          · exact .inl h1
          · refine .inr ⟨u, hu, ?_⟩
            rw [ht₂pre u (List.mem_toFinset.mp (hsub z hz hu))]
            exact hyu
        · rw [List.mem_singleton.mp hz] at hy ⊢
          rw [ht₂, Function.update_self] at hy ⊢
          rcases hrk y hy with h1 | ⟨u, hu, hyu⟩
          · exact .inl h1
          · refine .inr ⟨u, hu, ?_⟩
            rw [Function.update_of_ne (hne u (List.mem_toFinset.mp (hr1 hu)))]
            exact hyu)
    simp only [bigPeel, Query.run_bind]
    rw [← hr, ← ht₂, show pre ++ x :: rest = pre ++ [x] ++ rest by simp]
    exact ih

/-- **The core is sound on every gate.** When it accepts, the gate gives the cover certificate
of the candidate order: the positive answers were asked, the last sweep refused every other
letter at the word, and every cover zero follows by monotonicity from a refused search
question at a big set. -/
theorem leastCore_sound {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    SoundBranch (leastCore elems) := by
  intro G _ h
  obtain ⟨new, hrun, hleg, -, hdead, -⟩ := sweeps_spec G hall hnd (elems.length + 1) 1 []
    trivial (fun p hp => absurd hp List.not_mem_nil) (fun p hp => absurd hp List.not_mem_nil)
    (fun h => absurd h (by decide)) (by simp)
  rw [List.nil_append] at hrun hleg hdead
  set w := new.map Prod.fst with hw
  have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
  have hk := bigPeel_kept (oracle G) elems.toFinset w [] (fun _ => ∅) (by simpa using hwnd)
    List.Pairwise.nil (fun z hz => absurd hz List.not_mem_nil)
    (fun z hz => absurd hz List.not_mem_nil)
  simp only [List.nil_append] at hk
  set t := (bigPeel elems.toFinset [] w fun _ => ∅).run (oracle G) with ht
  have hrun₂ : (leastCore elems).run (oracle G) =
      if StrictOrderOn w.toFinset (below t) then (predChecks (below t) w).run (oracle G)
      else false := by
    simp only [leastCore, Query.run_bind, hrun, ← hw, ← ht]
    split_ifs <;> rfl
  rw [hrun₂] at h
  by_cases hs : StrictOrderOn w.toFinset (below t)
  swap
  · rw [if_neg hs] at h
    exact absurd h Bool.false_ne_true
  rw [if_pos hs, predChecks, run_allPositive] at h
  refine interClosed_of_coverCert G hs
    ⟨fun x hx => of_decide_eq_true (h x (List.mem_toFinset.mp hx)),
      fun d hd => hdead d fun hm => hd (List.mem_toFinset.mpr hm), fun p hp hen => ?_⟩
  obtain ⟨-, hxL, hyx, hcov⟩ := mem_covers.mp hp
  obtain ⟨hsub, hkept⟩ := hk p.2 (List.mem_toFinset.mp hxL)
  rcases hkept p.1 hyx with hb | ⟨u, hu, hyu⟩
  · refine (of_decide_eq_false hb : ¬G.Enabled p.2 _) (G.mono _ _ _ ?_ hen)
    intro z hz
    obtain ⟨hzL, hzu⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_erase.mpr ⟨fun hzy => hzu (mem_upSet.mpr ⟨hzL, .inl hzy⟩),
      Finset.mem_erase.mpr ⟨fun hzx => hzu (mem_upSet.mpr ⟨hzL, .inr ?_⟩),
        List.mem_toFinset.mpr (hall z)⟩⟩
    rw [hzx]
    exact hyx
  · exact hcov u (hsub hu) hyu hu

/-- **The recognizer is sound on every gate.** -/
theorem leastRecognize_sound {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    SoundBranch (leastRecognize elems) :=
  rejectAfter_sound (leastCore_sound hall hnd) _

/-- **The recognizer asks at most `n (n + 5) / 2` queries against every oracle**, whether or
not it comes from a gate. -/
theorem cost_leastRecognize_le (o : α → Finset α → Bool) (elems : List α) :
    (leastRecognize elems).cost o ≤ elems.length * (elems.length + 5) / 2 :=
  cost_rejectAfter_le o _ _

variable [Fintype α]

omit [DecidableEq α] [Fintype α] in
/-- A conjunction of single queries asks one query per element of the list. -/
private theorem cost_allOf_eq (o : α → Finset α → Bool) {ι : Type*} (f : ι → Query α Bool)
    (hf : ∀ i, (f i).cost o = 1) : ∀ is : List ι, (Query.allOf f is).cost o = is.length
  | [] => rfl
  | i :: is => by
    rw [Query.allOf, Query.cost_bind, Query.cost_bind, hf i, cost_allOf_eq o f hf is,
      Query.cost_done, List.length_cons]
    omega

omit [Fintype α] in
/-- Covers depend only on the relation on the letters. -/
private theorem covers_congr {L : Finset α} {lt lt₂ : α → α → Prop}
    [DecidableRel lt] [DecidableRel lt₂] (h : ∀ e ∈ L, ∀ d ∈ L, lt e d ↔ lt₂ e d) :
    covers L lt = covers L lt₂ := by
  ext p
  rw [mem_covers, mem_covers]
  constructor
  · rintro ⟨hy, hx, hyx, hb⟩
    exact ⟨hy, hx, (h _ hy _ hx).mp hyx, fun z hz h1 h2 =>
      hb z hz ((h _ hy _ hz).mpr h1) ((h _ hz _ hx).mpr h2)⟩
  · rintro ⟨hy, hx, hyx, hb⟩
    exact ⟨hy, hx, (h _ hy _ hx).mpr hyx, fun z hz h1 h2 =>
      hb z hz ((h _ hy _ hz).mp h1) ((h _ hz _ hx).mp h2)⟩

section BigYes

variable {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G)
  (hi : InterClosed (family (monotone_locallyPersistent G))) {E : Finset α} (hE : ∀ z, z ∈ E)
include hG hi hE

/-- **The big set answers as the kept set.** On a YES least gate, a live letter `x` whose
strict predecessors lie in `S` is enabled at the big set without `y` exactly when it is enabled
at `S` without `y`: both hold exactly when `y` is not a strict predecessor of `x`. -/
private theorem oracle_bigSet_eq {x : α} (hx : x ∈ sat G ∅) {S : Finset α}
    (hP : predSet (sat G ∅) (strictNeeds G) x ⊆ S) (y : α) :
    oracle G x ((E.erase x).erase y) = oracle G x (S.erase y) := by
  have key : ∀ T : Finset α, G.Enabled x T ↔ predSet (sat G ∅) (strictNeeds G) x ⊆ T :=
    fun T => (enabled_iff_of_isLeastGate hG hi x T).trans (and_iff_right hx)
  simp only [oracle]
  rw [decide_eq_decide, key, key]
  constructor
  · intro h e he
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h he)).1, hP he⟩
  · intro h e he
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (h he)).1,
      Finset.mem_erase.mpr ⟨(mem_predSet.mp he).2.1, hE e⟩⟩

/-- **The big-set peel of one letter is the peel.** On a YES least gate, for a live letter
whose strict predecessors lie in the kept set, the big-set peel and the peel run the same
tests, get the same answers and keep the same sets. -/
private theorem bigPeelOne_eq {x : α} (hx : x ∈ sat G ∅) (t : α → Finset α) :
    ∀ (ys : List α) (S M : Finset α), predSet (sat G ∅) (strictNeeds G) x ⊆ S →
      (bigPeelOne E t x S M ys).run (oracle G) = (peelOne t x S M ys).run (oracle G) ∧
        (bigPeelOne E t x S M ys).cost (oracle G) = (peelOne t x S M ys).cost (oracle G)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | y :: ys, S, M, hP => by
    rw [bigPeelOne, peelOne]
    split
    · rw [Query.run, Query.run, Query.cost_ask, Query.cost_ask,
        oracle_bigSet_eq hG hi hE hx hP y]
      cases hb : oracle G x (S.erase y)
      · obtain ⟨h1, h2⟩ := bigPeelOne_eq hx t ys S (insert y M) hP
        exact ⟨h1, congrArg (· + 1) h2⟩
      · have hP₂ : predSet (sat G ∅) (strictNeeds G) x ⊆ S.erase y :=
          ((enabled_iff_of_isLeastGate hG hi x _).mp (of_decide_eq_true hb)).2
        obtain ⟨h1, h2⟩ := bigPeelOne_eq hx t ys (S.erase y) M hP₂
        exact ⟨h1, congrArg (· + 1) h2⟩
    · exact bigPeelOne_eq hx t ys S M hP

/-- **The big-set peel is the peel.** On a YES least gate, along a legal word, the big-set
peel and the peel give the same table with the same number of queries. -/
private theorem bigPeel_eq :
    ∀ (rest pre : List α) (t : α → Finset α), Legal G.Enabled (pre ++ rest) →
      (bigPeel E pre rest t).run (oracle G) = (peel pre rest t).run (oracle G) ∧
        (bigPeel E pre rest t).cost (oracle G) = (peel pre rest t).cost (oracle G)
  | [], _, _, _ => ⟨rfl, rfl⟩
  | x :: rest, pre, t, hleg => by
    obtain ⟨-, hrest⟩ := (legalFrom_append ∅ pre (x :: rest)).mp hleg
    rw [Finset.union_empty] at hrest
    obtain ⟨hx, hP⟩ := (enabled_iff_of_isLeastGate hG hi x _).mp hrest.2.1
    obtain ⟨h1, h2⟩ := bigPeelOne_eq hG hi hE hx t pre.reverse pre.toFinset ∅ hP
    have ih := bigPeel_eq rest (pre ++ [x])
      (Function.update t x ((peelOne t x pre.toFinset ∅ pre.reverse).run (oracle G)).1)
      (by simpa using hleg)
    simp only [bigPeel, peel, Query.run_bind, Query.cost_bind, h1, h2, ih.1, ih.2, and_self]

end BigYes

omit [Fintype α] in
/-- The sweeps reach a legal word that refuses every other letter, from the empty word. -/
private theorem big_sweeps {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup)
    (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)] :
    ∃ new : List (α × ℕ), (sweeps elems (elems.length + 1) 1 []).run (oracle G) = new ∧
      Legal G.Enabled (new.map Prod.fst) ∧
      (∀ p ∈ new, 2 ≤ p.2 → ¬G.Enabled p.1 (lowSet new p.2)) ∧
      (∀ d, d ∉ new.map Prod.fst → ¬G.Enabled d (new.map Prod.fst).toFinset) ∧
      (sweeps elems (elems.length + 1) 1 []).cost (oracle G) + new.length +
          (new.length + 1) * new.length ≤
        (new.length + 1) * elems.length + (new.map fun p => p.2 + 1).sum := by
  obtain ⟨new, hrun, hleg, hlay, hdead, hcost⟩ := sweeps_spec G hall hnd (elems.length + 1) 1 []
    trivial (fun p hp => absurd hp List.not_mem_nil) (fun p hp => absurd hp List.not_mem_nil)
    (fun h => absurd h (by decide)) (by simp)
  rw [List.nil_append] at hrun hleg hlay hdead
  simp only [List.length_nil, Nat.zero_add, Nat.mul_one] at hcost
  exact ⟨new, hrun, hleg, hlay, hdead, hcost⟩

/-- **The word and the candidate on a YES gate.** On a gate whose family is closed under
intersection, a legal word that refuses every other letter holds exactly the live letters,
and the peel of it gives the strict needs relation there. -/
private theorem big_word_facts {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)]
    (hi : InterClosed (family (monotone_locallyPersistent G))) {w : List α}
    (hleg : Legal G.Enabled w) (hdead : ∀ d, d ∉ w → ¬G.Enabled d w.toFinset) :
    w.toFinset = sat G ∅ ∧ ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅,
      below ((peel [] w fun _ => ∅).run (oracle G)) e d ↔ e ≠ d ∧ e ∈ needs G d := by
  have hL : w.toFinset = sat G ∅ := by
    have hr := reachable_of_legalFrom Reachable.empty hleg
    rw [Finset.union_empty] at hr
    refine le_antisymm (subset_sat G ∅ hr (Finset.disjoint_empty_right _)) ?_
    refine subset_of_fixed G ?_ _ (sat_reachable G ∅) (Finset.disjoint_empty_right _)
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨-, -, hxS, hen⟩ := Finset.mem_filter.mp hx
    exact hdead x (fun hm => hxS (List.mem_toFinset.mpr hm)) hen
  have hpeel := peel_run_eq G hi hleg hL w [] (fun _ => ∅) (List.nil_append w).symm
    (fun y hy => absurd hy List.not_mem_nil) List.Pairwise.nil
  refine ⟨hL, fun e he d hd => ?_⟩
  rw [← hL] at hd
  show e ∈ (peel [] w fun _ => ∅).run (oracle G) d ↔ _
  rw [hpeel d (List.mem_toFinset.mp hd), mem_predSet]
  exact and_iff_right he

/-- **The core accepts every YES least gate.** The big-set peel asks the questions of `peel`
and gets its answers, so it returns the strict predecessors, and the positive answers hold. -/
theorem run_leastCore {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup)
    {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G)
    (hi : InterClosed (family (monotone_locallyPersistent G))) :
    (leastCore elems).run (oracle G) = true := by
  obtain ⟨new, hrun, hleg, -, hdead, -⟩ := big_sweeps hall hnd G
  set w := new.map Prod.fst with hw
  have hbig := bigPeel_eq hG hi (fun z => List.mem_toFinset.mpr (hall z)) w [] (fun _ => ∅)
    (by simpa using hleg)
  obtain ⟨hL, hlt⟩ := big_word_facts hi hleg hdead
  set t := (peel [] w fun _ => ∅).run (oracle G) with ht
  have hs : StrictOrderOn w.toFinset (below t) := by
    rw [hL]
    exact strictOrderOn_needs G hlt
  have hc := coverCert_of_reachable_iff G hs (by rw [hL]; exact reachable_iff_isDown_needs G hi hlt)
  simp only [leastCore, Query.run_bind, hrun, ← hw, hbig.1]
  rw [if_pos hs, predChecks, run_allPositive]
  exact fun x hx => decide_eq_true (hc.1 x (List.mem_toFinset.mpr hx))

/-- **The core asks the queries of `peelRecognize` less its cover zeros**, on every YES least
gate. -/
theorem cost_leastCore_add_card_covers {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)]
    (hG : IsLeastGate G) (hi : InterClosed (family (monotone_locallyPersistent G))) :
    (leastCore elems).cost (oracle G) + (covers (sat G ∅) (strictNeeds G)).card =
      (peelRecognize elems).cost (oracle G) := by
  obtain ⟨new, hrun, hleg, -, hdead, -⟩ := big_sweeps hall hnd G
  set w := new.map Prod.fst with hw
  have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
  have hbig := bigPeel_eq hG hi (fun z => List.mem_toFinset.mpr (hall z)) w [] (fun _ => ∅)
    (by simpa using hleg)
  obtain ⟨hL, hlt⟩ := big_word_facts hi hleg hdead
  set t := (peel [] w fun _ => ∅).run (oracle G) with ht
  have hs : StrictOrderOn w.toFinset (below t) := by
    rw [hL]
    exact strictOrderOn_needs G hlt
  have hc := coverCert_of_reachable_iff G hs (by rw [hL]; exact reachable_iff_isDown_needs G hi hlt)
  have hcore : (leastCore elems).cost (oracle G) =
      (sweeps elems (elems.length + 1) 1 []).cost (oracle G) +
        ((peel [] w fun _ => ∅).cost (oracle G) + w.length) := by
    simp only [leastCore, Query.cost_bind, hrun, ← hw, hbig.1, hbig.2]
    rw [if_pos hs, predChecks, cost_allPositive_of_forall _ _ _ _ fun x hx =>
      decide_eq_true (hc.1 x (List.mem_toFinset.mpr hx))]
  have hrec : (peelRecognize elems).cost (oracle G) =
      (sweeps elems (elems.length + 1) 1 []).cost (oracle G) +
        ((peel [] w fun _ => ∅).cost (oracle G) +
          (w.length + (coverList (below t) w).length)) := by
    simp only [peelRecognize, Query.cost_bind, hrun, ← hw, ← ht]
    rw [if_pos hs, verify, Query.cost_bind, Query.cost_bind,
      cost_allOf_eq _ _ (fun _ => rfl), cost_allOf_eq _ _ (fun _ => rfl)]
    rfl
  have hcov : (coverList (below t) w).length = (covers (sat G ∅) (strictNeeds G)).card := by
    rw [length_coverList hwnd, hL, covers_congr hlt]
    rfl
  rw [hcore, hrec, hcov]
  omega

/-- **The count on YES least gates.** On a list of `n` distinct letters that holds every
letter, the core asks at most `n (n + 5) / 2` queries against every YES least gate: the sweeps
and the peel at most `n (n + 3) / 2`, and at most `n` positive answers. -/
theorem cost_leastCore_le {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup)
    {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G)
    (hi : InterClosed (family (monotone_locallyPersistent G))) :
    (leastCore elems).cost (oracle G) ≤ elems.length * (elems.length + 5) / 2 := by
  obtain ⟨new, hrun, hleg, hlay, -, hcost⟩ := big_sweeps hall hnd G
  have hbig := bigPeel_eq hG hi (fun z => List.mem_toFinset.mpr (hall z)) (new.map Prod.fst) []
    (fun _ => ∅) (by simpa using hleg)
  have hpeel := cost_peel_add_le G hleg hlay new [] (fun _ => ∅) (List.nil_append new).symm
    (fun p hp => absurd hp List.not_mem_nil)
  simp only [List.map_nil, List.length_nil, Nat.zero_add] at hpeel
  have hwnd := (LocalPersistence.legalFrom_nodup _ _ hleg).1
  have hm := length_le_of_nodup hall hwnd
  rw [List.length_map] at hm
  set t := (bigPeel elems.toFinset [] (new.map Prod.fst) fun _ => ∅).run (oracle G) with ht
  have hcostrec : (leastCore elems).cost (oracle G) =
      (sweeps elems (elems.length + 1) 1 []).cost (oracle G) +
        ((bigPeel elems.toFinset [] (new.map Prod.fst) fun _ => ∅).cost (oracle G) +
          if StrictOrderOn (new.map Prod.fst).toFinset (below t) then
            (predChecks (below t) (new.map Prod.fst)).cost (oracle G) else 0) := by
    simp only [leastCore, Query.cost_bind, hrun, ← ht]
    split_ifs <;> rfl
  have hv : (if StrictOrderOn (new.map Prod.fst).toFinset (below t) then
      (predChecks (below t) (new.map Prod.fst)).cost (oracle G) else 0) ≤ new.length := by
    split_ifs
    · have h := cost_allPositive_le (oracle G) id
        (predSet (new.map Prod.fst).toFinset (below t)) (new.map Prod.fst)
      rw [List.length_map] at h
      exact h
    · exact Nat.zero_le _
  have hsum : ∀ l : List (α × ℕ),
      (l.map fun p => p.2 + 1).sum = (l.map Prod.snd).sum + l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
  have hmono := sum_range_add_two_mono hm
  have htwo := sum_range_add_two elems.length
  have hmul : (new.length + 1) * elems.length =
      (new.length + 1) * new.length + (new.length + 1) * (elems.length - new.length) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hm]
  have hring : elems.length * (elems.length + 5) =
      elems.length * (elems.length + 3) + 2 * elems.length := by ring
  rw [hcostrec, hbig.2]
  rw [hsum new, hmul] at hcost
  omega

/-- The core decides least gates; the budget is needed for the count, not for the answer. -/
theorem leastCore_decidesLeast {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) :
    DecidesLeast (leastCore elems) :=
  fun G _ hG => ⟨leastCore_sound hall hnd G, run_leastCore hall hnd hG⟩

/-- **The recognizer decides least gates.** -/
theorem leastRecognize_decidesLeast {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) : DecidesLeast (leastRecognize elems) :=
  decidesLeast_rejectAfter (leastCore_sound hall hnd) fun _ _ hG hi =>
    ⟨run_leastCore hall hnd hG hi, cost_leastCore_le hall hnd hG hi⟩

end BigSet

/-- **The upper bound for least gates.** On `Fin n` some algorithm decides least gates, is
sound on every gate, and asks at most `n (n + 5) / 2` queries against every oracle. -/
theorem exists_least_recognizer (n : ℕ) :
    ∃ q : Query (Fin n) Bool, DecidesLeast q ∧ SoundBranch q ∧
      ∀ o : Fin n → Finset (Fin n) → Bool, q.cost o ≤ n * (n + 5) / 2 := by
  refine ⟨leastRecognize (List.finRange n),
    leastRecognize_decidesLeast (fun x => List.mem_finRange x) (List.nodup_finRange n),
    leastRecognize_sound (fun x => List.mem_finRange x) (List.nodup_finRange n), fun o => ?_⟩
  simpa using cost_leastRecognize_le o (List.finRange n)

/-- **The recognizer does not decide every gate.** On one free and three dependent letters,
the hybrid gate whose exception sends the free letter to the first dependent letter is a YES
gate, and the recognizer rejects it after 13 queries: at the big set without the second
dependent letter and the free letter, the third dependent letter makes the gate answer
`true`, so the peel drops a strict predecessor. -/
theorem leastRecognize_not_decides :
    ¬Decides (leastRecognize [.inl 0, .inr 0, .inr 1, .inr 2] : Query (Fin 1 ⊕ Fin 3) Bool) := by
  intro h
  have h1 := (h (hybGate fun _ : Fin 1 => (0 : Fin 3))).mpr (interClosed_hybGate _)
  revert h1
  decide

/-! ## The lower side -/

section Lower

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ] [Fintype β]

omit [Fintype β] in
/-- In a gate that always enables the letters of `β`, every set of letters of `β` is
reachable. -/
private theorem low_reachable_image_inl (G : MonotoneGate (β ⊕ τ))
    (hG : ∀ b S, G.Enabled (.inl b) S) (A : Finset β) :
    Reachable G.Enabled (A.image Sum.inl) := by
  have h := reachable_union_enabled G Reachable.empty (A.image Sum.inl) fun z hz => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
    exact hG b ∅
  rwa [Finset.empty_union] at h

omit [Fintype β] in
/-- A letter of `τ` does not lie in the image of `β`. -/
private theorem low_inr_notMem_image (A : Finset β) (y : τ) :
    (Sum.inr y : β ⊕ τ) ∉ A.image Sum.inl := by
  simp

omit [Fintype β] in
/-- A letter enabled at the empty set has a least step there. -/
private theorem low_least_empty {G : MonotoneGate (β ⊕ τ)} {w : β ⊕ τ} (S : Finset (β ⊕ τ))
    (h : G.Enabled w ∅) :
    ∃ R ⊆ S, w ∉ R ∧ Reachable G.Enabled R ∧ Reachable G.Enabled (insert w R) :=
  ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, Reachable.empty,
    Reachable.insert Reachable.empty (Finset.notMem_empty _) h⟩

/-- The reference gate is a least gate. -/
theorem isLeastGate_base : IsLeastGate (base β τ) := by
  rintro (b | y) S h
  · exact low_least_empty S trivial
  · have hR := low_reachable_image_inl (base β τ) (fun _ _ => trivial) Finset.univ
    refine ⟨Finset.univ.image Sum.inl, fun z hz => ?_, low_inr_notMem_image _ y, hR,
      Reachable.insert hR (low_inr_notMem_image _ y) fun b =>
        Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
    exact h b

/-- The gate changed at a dependent letter to need all of `β` but one of two letters is a
least gate. -/
theorem isLeastGate_alt (x : τ) (i j : β) : IsLeastGate (alt x i j) := by
  rintro (b | y) S h
  · exact low_least_empty S trivial
  · have hfree : ∀ b S, (alt x i j).Enabled (.inl b) S := fun _ _ => trivial
    by_cases hy : y = x
    · have hside : (∀ b : β, b ≠ i → .inl b ∈ S) ∨ ∀ b : β, b ≠ j → .inl b ∈ S := by
        simpa [alt, hy] using h
      obtain ⟨k, hk, hkij⟩ : ∃ k : β, (∀ b : β, b ≠ k → .inl b ∈ S) ∧ (k = i ∨ k = j) :=
        hside.elim (fun h => ⟨i, h, .inl rfl⟩) fun h => ⟨j, h, .inr rfl⟩
      have hR := low_reachable_image_inl (alt x i j) hfree (Finset.univ.erase k)
      have hmem : ∀ b : β, b ≠ k →
          (Sum.inl b : β ⊕ τ) ∈ (Finset.univ.erase k).image Sum.inl :=
        fun b hb => Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
      refine ⟨(Finset.univ.erase k).image Sum.inl, fun z hz => ?_, low_inr_notMem_image _ y,
        hR, Reachable.insert hR (low_inr_notMem_image _ y) ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
        exact hk b (Finset.mem_erase.mp hb).1
      · show (alt x i j).Enabled (.inr y) _
        simp only [alt, if_pos hy]
        rcases hkij with rfl | rfl
        · exact .inl hmem
        · exact .inr hmem
    · have hR := low_reachable_image_inl (alt x i j) hfree Finset.univ
      have hall : ∀ b : β, (Sum.inl b : β ⊕ τ) ∈ S := by simpa [alt, hy] using h
      refine ⟨Finset.univ.image Sum.inl, fun z hz => ?_, low_inr_notMem_image _ y, hR,
        Reachable.insert hR (low_inr_notMem_image _ y) ?_⟩
      · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
        exact hall b
      · show (alt x i j).Enabled (.inr y) _
        simp only [alt, if_neg hy]
        exact fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)

/-- The gate changed at a free letter `i` to need `j` or `k` is a least gate when `j` and `k`
differ from `i`. -/
theorem isLeastGate_altFree {i j k : β} (hji : j ≠ i) (hki : k ≠ i) :
    IsLeastGate (altFree τ i j k) := by
  have hone : ∀ m : β, m ≠ i →
      Reachable (altFree τ i j k).Enabled {(Sum.inl m : β ⊕ τ)} := fun m hmi => by
    have h1 := Reachable.insert (E := (altFree τ i j k).Enabled) Reachable.empty
      (Finset.notMem_empty (Sum.inl m)) fun h => absurd h hmi
    rwa [insert_empty_eq] at h1
  rintro (b | y) S h
  · by_cases hb : b = i
    · obtain ⟨m, hmS, hmi, hm⟩ : ∃ m : β, (Sum.inl m : β ⊕ τ) ∈ S ∧ m ≠ i ∧ (m = j ∨ m = k) :=
        (h hb).elim (fun h => ⟨j, h, hji, .inl rfl⟩) fun h => ⟨k, h, hki, .inr rfl⟩
      refine ⟨{Sum.inl m}, Finset.singleton_subset_iff.mpr hmS, ?_, hone m hmi,
        Reachable.insert (hone m hmi) ?_ fun _ => ?_⟩
      · simpa [hb] using Ne.symm hmi
      · simpa [hb] using Ne.symm hmi
      · rcases hm with rfl | rfl
        · exact .inl (Finset.mem_singleton_self _)
        · exact .inr (Finset.mem_singleton_self _)
    · exact low_least_empty S fun h => absurd h hb
  · have hall : ∀ b : β, (Sum.inl b : β ⊕ τ) ∈ S := h
    have hR : Reachable (altFree τ i j k).Enabled (Finset.univ.image Sum.inl) := by
      have h2 := reachable_union_enabled (altFree τ i j k) (hone j hji)
        (Finset.univ.image Sum.inl) fun v hv => by
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
          exact fun _ => .inl (Finset.mem_singleton_self _)
      rwa [Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))] at h2
    refine ⟨Finset.univ.image Sum.inl, fun z hz => ?_, low_inr_notMem_image _ y, hR,
      Reachable.insert hR (low_inr_notMem_image _ y) fun b =>
        Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hz
    exact hall b

/-- The gate changed at a dependent letter `x` to also need `y` or `z` is a least gate when
`y` and `z` differ from `x`. -/
theorem isLeastGate_altDep {x y z : τ} (hyx : y ≠ x) (hzx : z ≠ x) :
    IsLeastGate (altDep β x y z) := by
  have hR := low_reachable_image_inl (altDep β x y z) (fun _ _ => trivial) Finset.univ
  have himg : ∀ b : β, (Sum.inl b : β ⊕ τ) ∈ Finset.univ.image Sum.inl :=
    fun b => Finset.mem_image_of_mem _ (Finset.mem_univ b)
  rintro (b | w) S h
  · exact low_least_empty S trivial
  · obtain ⟨hall, hw⟩ := h
    by_cases hwx : w = x
    · subst hwx
      obtain ⟨m, hmS, hmx, hm⟩ :
          ∃ m : τ, (Sum.inr m : β ⊕ τ) ∈ S ∧ m ≠ w ∧ (m = y ∨ m = z) :=
        (hw rfl).elim (fun h => ⟨y, h, hyx, .inl rfl⟩) fun h => ⟨z, h, hzx, .inr rfl⟩
      have hR1 : Reachable (altDep β w y z).Enabled
          (insert (.inr m) (Finset.univ.image Sum.inl)) :=
        Reachable.insert hR (low_inr_notMem_image _ m) ⟨himg, fun h => absurd h hmx⟩
      refine ⟨insert (.inr m) (Finset.univ.image Sum.inl), fun v hv => ?_, ?_, hR1,
        Reachable.insert hR1 ?_ ⟨fun b => Finset.mem_insert_of_mem (himg b), fun _ => ?_⟩⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmS
        · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
          exact hall b
      · simp [Ne.symm hmx]
      · simp [Ne.symm hmx]
      · rcases hm with rfl | rfl
        · exact .inl (Finset.mem_insert_self _ _)
        · exact .inr (Finset.mem_insert_self _ _)
    · refine ⟨Finset.univ.image Sum.inl, fun v hv => ?_, low_inr_notMem_image _ w, hR,
        Reachable.insert hR (low_inr_notMem_image _ w) ⟨himg, fun h => absurd h hwx⟩⟩
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
      exact hall b

variable [Fintype τ]

/-- Against the reference gate an algorithm that decides least gates asks about each
dependent letter at a set that misses exactly `i` from `β`, for all but one `i`: the gates
`alt x i j` that make the difference are least gates. -/
private theorem exists_hits_low {q : Query (β ⊕ τ) Bool} (hq : DecidesLeast q) :
    ∃ I : Finset (τ × β), (∀ p ∈ I, Hit (q.asked (oracle (base β τ))) p.1 p.2) ∧
      Fintype.card τ * (Fintype.card β - 1) ≤ I.card := by
  classical
  set l := q.asked (oracle (base β τ)) with hl
  refine ⟨Finset.univ.filter fun p : τ × β => Hit l p.1 p.2,
    fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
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
    have hbase : q.run (oracle (base β τ)) = true :=
      (hq (base β τ) isLeastGate_base).mpr interClosed_base
    rw [← hrun] at hbase
    exact not_interClosed_alt x hij ((hq (alt x i j) (isLeastGate_alt x i j)).mp hbase)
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

/-- **The sharper lower bound for least gates.** With at least three free and three dependent
letters, an algorithm that decides least gates asks at least `card β * (card τ + 1)` queries
against the reference gate: the argument of `cost_ge_of_decides_sharp` uses correctness at
`base`, `alt`, `altDep` and `altFree` only, and these are least gates. -/
theorem cost_ge_of_decidesLeast_sharp {q : Query (β ⊕ τ) Bool} (hq : DecidesLeast q)
    (hβ : 3 ≤ Fintype.card β) (hτ : 3 ≤ Fintype.card τ) :
    Fintype.card β * (Fintype.card τ + 1) ≤ q.cost (oracle (base β τ)) := by
  classical
  set l := q.asked (oracle (base β τ)) with hl
  have hbase : q.run (oracle (base β τ)) = true :=
    (hq (base β τ) isLeastGate_base).mpr interClosed_base
  have hdep : ∀ x : τ, ∃ p ∈ l, Region (.inr (.inl x)) p := by
    intro x
    by_contra hno
    obtain ⟨y, z, hyx, hzx, hyz⟩ := exists_two_ne hτ x
    have hagree : ∀ p ∈ l, oracle (altDep β x y z) p.1 p.2 = oracle (base β τ) p.1 p.2 :=
      fun p hp => oracle_altDep x y z fun hx hall => hno ⟨p, hp, hx, hall⟩
    rw [← (Query.asked_congr q hagree).2] at hbase
    exact not_interClosed_altDep hyx hzx hyz
      ((hq (altDep β x y z) (isLeastGate_altDep hyx hzx)).mp hbase)
  have hfree : ∀ i : β, ∃ p ∈ l, Region (.inr (.inr i) : (τ × β) ⊕ (τ ⊕ β)) p := by
    intro i
    by_contra hno
    obtain ⟨j, k, hji, hki, hjk⟩ := exists_two_ne hβ i
    have hagree : ∀ p ∈ l, oracle (altFree τ i j k) p.1 p.2 = oracle (base β τ) p.1 p.2 :=
      fun p hp => oracle_altFree i j k (fun hi => hno ⟨p, hp, hi⟩) p.2
    rw [← (Query.asked_congr q hagree).2] at hbase
    exact not_interClosed_altFree hji hki hjk
      ((hq (altFree τ i j k) (isLeastGate_altFree hji hki)).mp hbase)
  obtain ⟨I, hI, hcard⟩ := exists_hits_low hq
  have hle : (I.disjSum (Finset.univ : Finset (τ ⊕ β))).card ≤ l.length := by
    refine card_le_length_of_hit _ l Region ?_ fun a _ a₂ _ r => region_disjoint a a₂ r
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

/-- In the reference gate a letter of `β` strictly needs nothing: the set of that letter
alone is reachable. -/
private theorem low_not_strictNeeds_inl (e : β ⊕ τ) (y : β) :
    ¬strictNeeds (base β τ) e (.inl y) := by
  rintro ⟨hne, he⟩
  have hr : Reachable (base β τ).Enabled {.inl y} :=
    (reachable_base_iff _).mpr fun x hx => absurd hx (by simp)
  exact hne (Finset.mem_singleton.mp
    ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_singleton_self _)))

/-- In the reference gate a strict predecessor is a letter of `β`: a letter of `τ` is
reachable together with all the letters of `β` alone. -/
private theorem low_exists_inl_of_strictNeeds {e d : β ⊕ τ}
    (h : strictNeeds (base β τ) e d) : ∃ y, e = .inl y := by
  cases d with
  | inl y => exact absurd h (low_not_strictNeeds_inl e y)
  | inr x =>
    obtain ⟨hne, he⟩ := h
    have hr : Reachable (base β τ).Enabled (insert (.inr x) (Finset.univ.image Sum.inl)) :=
      (reachable_base_iff _).mpr fun _ _ b =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))
    rcases Finset.mem_insert.mp ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_insert_self _ _))
      with h | h
    · exact absurd h hne
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨y, rfl⟩

/-- The order of the reference gate has height at most two: a free letter strictly needs
nothing, and a dependent letter strictly needs free letters only. -/
theorem heightLE_base : HeightLE (base β τ) 2 := by
  rintro ⟨c, -, hc⟩
  obtain ⟨y, hy⟩ := low_exists_inl_of_strictNeeds (hc 1 2 (by decide))
  exact low_not_strictNeeds_inl (c 0) y (hy ▸ hc 0 1 (by decide))

/-- The reference gate is a YES gate of height at most two. -/
theorem yesHeightLE_base : YesHeightLE (base β τ) 2 :=
  ⟨interClosed_base, heightLE_base⟩

end Lower

/-- **The lower bound for least gates in closed form.** On `Fin (n - n / 2) ⊕ Fin (n / 2)`, an
alphabet of `n ≥ 6` letters, an algorithm that decides least gates asks at least
`⌊(n + 1)² / 4⌋` queries against some YES least gate of height at most two. -/
theorem exists_cost_ge_least_sharp (n : ℕ) (hn : 6 ≤ n)
    {q : Query (Fin (n - n / 2) ⊕ Fin (n / 2)) Bool} (hq : DecidesLeast q) :
    ∃ (G : MonotoneGate (Fin (n - n / 2) ⊕ Fin (n / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      IsLeastGate G ∧ YesHeightLE G 2 ∧ (n + 1) ^ 2 / 4 ≤ q.cost (oracle G) := by
  have h := cost_ge_of_decidesLeast_sharp hq (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin, Fintype.card_fin, sharp_bound] at h
  exact ⟨base _ _, inferInstance, isLeastGate_base, yesHeightLE_base, h⟩

/-! ## The height-two branch for least gates -/

section TwoBranch

variable {α : Type*} [DecidableEq α]

/-- **VERIFY of the least-gate branch.** For a candidate order `lt` on the word `w` of the
bottoms and the tops `T`: ask every top at its candidate predecessors, then every letter of
`elems` outside `w` at `w`, stopping at the first answer against the certificate. True when
every top is enabled and every other letter refused. No cover zero is asked. -/
def leastTwoVerify (elems w T : List α) (lt : α → α → Prop) [DecidableRel lt] :
    Query α Bool :=
  (allPositive id (predSet w.toFinset lt) T).bind fun a =>
    if a then quiet ∅ w.toFinset elems else .done false

/-- **The height-two branch for least gates.** Ask every letter at the empty set; the
positive letters are the bottoms `B`. Ask every other letter at `B`; the positive letters are
the tops `T`. For every top `x` and bottom `y`, ask `x` at `B` without `y` together with `T`
without `x`; the refused pairs put `y` below `x`. Then run `leastTwoVerify` on `B ++ T`. The
answer `true` accepts; `false` is no verdict. -/
def leastTwoBranch (elems : List α) : Query α Bool :=
  (positives id (fun _ => ∅) elems).bind fun B =>
    (positives id (fun _ => B.toFinset) (elems.filter fun x => decide (x ∉ B))).bind fun T =>
      (positives Prod.fst (fun p => B.toFinset.erase p.2 ∪ T.toFinset.erase p.1)
        (T ×ˢ B)).bind fun P =>
          leastTwoVerify elems (B ++ T) T
            (refusedBelow ((T ×ˢ B).filter fun p => decide (p ∉ P)))

/-- **The height-two recognizer for least gates.** The least-gate branch, with
`peelRecognize` as the fallback. -/
def leastTwoRecognize (elems : List α) : Query α Bool :=
  acceptElse (leastTwoBranch elems) (peelRecognize elems)

section TwoUnfold

variable (o : α → Finset α → Bool)

omit [DecidableEq α] in
/-- The value of `positives`: the elements answered positively, in order. -/
private theorem run_positives {ι : Type*} (x : ι → α) (S : ι → Finset α) :
    ∀ is : List ι, (positives x S is).run o = is.filter fun i => o (x i) (S i)
  | [] => rfl
  | i :: is => by
    simp only [positives, Query.run, Query.run_bind, run_positives x S is, List.filter_cons]

omit [DecidableEq α] in
/-- `positives` asks one query per element of the list. -/
private theorem cost_positives {ι : Type*} (x : ι → α) (S : ι → Finset α) :
    ∀ is : List ι, (positives x S is).cost o = is.length
  | [] => rfl
  | i :: is => by
    rw [positives, Query.cost_ask, Query.cost_bind, cost_positives x S is, Query.cost_done]
    rfl

/-- When every asked letter is refused, `quiet` asks every letter of the list outside `K` and
`S`. -/
private theorem cost_quiet_eq (K S : Finset α) :
    ∀ cs : List α, (∀ x ∈ cs, x ∉ K → x ∉ S → o x S = false) →
      (quiet K S cs).cost o = (cs.filter fun x => decide (x ∉ K ∧ x ∉ S)).length
  | [], _ => rfl
  | x :: cs, h => by
    have ih := cost_quiet_eq K S cs fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [quiet]
    split
    · rename_i hx
      rw [List.filter_cons_of_neg (by rcases hx with h | h <;> simp [h])]
      exact ih
    · rename_i hx
      rw [not_or] at hx
      rw [Query.cost_ask, h x List.mem_cons_self hx.1 hx.2,
        List.filter_cons_of_pos (by simpa using hx), List.length_cons, if_neg Bool.false_ne_true,
        ih]

/-- The answer of VERIFY of the least-gate branch: every top positive at its candidate
predecessors, and `quiet` passes. -/
private theorem run_twoVerify (elems w T : List α) (lt : α → α → Prop) [DecidableRel lt] :
    (leastTwoVerify elems w T lt).run o = true ↔
      (∀ x ∈ T, o x (predSet w.toFinset lt x) = true) ∧
        (quiet ∅ w.toFinset elems).run o = true := by
  rw [leastTwoVerify, Query.run_bind]
  cases h : (allPositive id (predSet w.toFinset lt) T).run o
  · have h1 : ¬∀ x ∈ T, o x (predSet w.toFinset lt x) = true := fun h2 =>
      Bool.false_ne_true (h ▸ (run_allPositive o id _ T).mpr h2)
    simp only [Bool.false_eq_true, if_false, Query.run]
    exact ⟨False.elim, fun h2 => absurd h2.1 h1⟩
  · rw [if_pos rfl]
    exact ⟨fun h2 => ⟨(run_allPositive o id _ T).mp h, h2⟩, fun h2 => h2.2⟩

/-- When every top is positive at its candidate predecessors, VERIFY of the least-gate branch
asks one query per top and those of `quiet`. -/
private theorem cost_twoVerify (elems w T : List α) (lt : α → α → Prop) [DecidableRel lt]
    (h : ∀ x ∈ T, o x (predSet w.toFinset lt x) = true) :
    (leastTwoVerify elems w T lt).cost o = T.length + (quiet ∅ w.toFinset elems).cost o := by
  rw [leastTwoVerify, Query.cost_bind, cost_allPositive_of_forall o id _ T h,
    (run_allPositive o id _ T).mpr h, if_pos rfl]

/-- The bottoms found by the least-gate branch: the letters positive at the empty set. -/
private def twoB (elems : List α) : List α := elems.filter fun x => o x ∅

/-- The tops found by the least-gate branch: the other letters positive at the bottoms. -/
private def twoT (elems : List α) : List α :=
  (elems.filter fun x => decide (x ∉ twoB o elems)).filter fun x => o x (twoB o elems).toFinset

/-- The pairs of a top and a bottom at which the top is positive at the bottoms without the
bottom together with the tops without the top. -/
private def twoP (elems : List α) : List (α × α) :=
  (twoT o elems ×ˢ twoB o elems).filter fun p =>
    o p.1 ((twoB o elems).toFinset.erase p.2 ∪ (twoT o elems).toFinset.erase p.1)

/-- The refused pairs: the candidate order of the least-gate branch. -/
private def twoR (elems : List α) : List (α × α) :=
  (twoT o elems ×ˢ twoB o elems).filter fun p => decide (p ∉ twoP o elems)

/-- The value of the least-gate branch is that of its VERIFY on the bottoms, the tops and the
refused pairs. -/
private theorem run_twoBranch_eq (elems : List α) :
    (leastTwoBranch elems).run o =
      (leastTwoVerify elems (twoB o elems ++ twoT o elems) (twoT o elems)
        (refusedBelow (twoR o elems))).run o := by
  simp only [leastTwoBranch, Query.run_bind, run_positives]
  rfl

/-- The queries of the least-gate branch: every letter at the empty set, the other letters at
the bottoms, every pair of a top and a bottom, and VERIFY. -/
private theorem cost_twoBranch_eq_sum (elems : List α) :
    (leastTwoBranch elems).cost o =
      elems.length + ((elems.filter fun x => decide (x ∉ twoB o elems)).length +
        ((twoT o elems ×ˢ twoB o elems).length +
          (leastTwoVerify elems (twoB o elems ++ twoT o elems) (twoT o elems)
            (refusedBelow (twoR o elems))).cost o)) := by
  simp only [leastTwoBranch, Query.cost_bind, run_positives, cost_positives]
  rfl

/-- A top of the least-gate branch is not one of its bottoms. -/
private theorem notMem_twoB_of_mem_twoT {elems : List α} {x : α} (hx : x ∈ twoT o elems) :
    x ∉ twoB o elems := by
  have := (List.mem_filter.mp (List.mem_filter.mp hx).1).2
  simpa using this

/-- A refused pair of the least-gate branch is a top and a bottom. -/
private theorem mem_twoR {elems : List α} {x y : α} (h : (x, y) ∈ twoR o elems) :
    x ∈ twoT o elems ∧ y ∈ twoB o elems :=
  List.mem_product.mp (List.mem_filter.mp h).1

/-- A refused pair of the least-gate branch was refused at its search set. -/
private theorem twoR_refused {elems : List α} {x y : α} (h : (x, y) ∈ twoR o elems) :
    o x ((twoB o elems).toFinset.erase y ∪ (twoT o elems).toFinset.erase x) = false := by
  obtain ⟨hp, hn⟩ := List.mem_filter.mp h
  by_contra hb
  exact of_decide_eq_true hn (List.mem_filter.mpr ⟨hp, by simpa using hb⟩)

end TwoUnfold

/-- **The branch is sound on every gate.** The candidate order joins tops to bottoms only, so
it is a strict order; when every check passes, the gate gives its cover certificate, each
cover zero following by monotonicity from a refused search question. -/
theorem leastTwoBranch_sound {elems : List α} (hall : ∀ x, x ∈ elems) :
    SoundBranch (leastTwoBranch elems) := by
  intro G _ h
  rw [run_twoBranch_eq, run_twoVerify, run_quiet] at h
  obtain ⟨hpred, hdead⟩ := h
  refine interClosed_of_coverCert (L := (twoB (oracle G) elems ++ twoT (oracle G) elems).toFinset)
    (lt := refusedBelow (twoR (oracle G) elems)) G
    ⟨fun x _ hxx => ?_, fun x _ y _ z _ hxy hyz => ?_⟩
    ⟨fun x hx => ?_, fun d hd => hdead d (hall d) (Finset.notMem_empty d) hd, fun p hp => ?_⟩
  · exact notMem_twoB_of_mem_twoT _ (mem_twoR _ hxx).1 (mem_twoR _ hxx).2
  · exact absurd (mem_twoR _ hyz).2 (notMem_twoB_of_mem_twoT _ (mem_twoR _ hxy).1)
  · rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hxB | hxT
    · exact G.mono x ∅ _ (Finset.empty_subset _) (of_decide_eq_true (List.mem_filter.mp hxB).2)
    · exact of_decide_eq_true (hpred x hxT)
  · obtain ⟨-, -, hyx, -⟩ := mem_covers.mp hp
    have hR : (p.2, p.1) ∈ twoR (oracle G) elems := hyx
    intro hen
    refine Bool.false_ne_true ((twoR_refused _ hR).symm.trans (decide_eq_true
      (G.mono p.2 _ _ (fun z hz => ?_) hen)))
    obtain ⟨hzL, hzu⟩ := Finset.mem_sdiff.mp hz
    have hzy : z ≠ p.1 := fun h => hzu (mem_upSet.mpr ⟨hzL, .inl h⟩)
    rcases List.mem_append.mp (List.mem_toFinset.mp hzL) with hzB | hzT
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzy, List.mem_toFinset.mpr hzB⟩)
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun hzx => ?_,
        List.mem_toFinset.mpr hzT⟩)
      exact hzu (mem_upSet.mpr ⟨hzL, .inr (hzx ▸ hyx)⟩)

variable [Fintype α]

section TwoRun

variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- A bottom is a live letter with no live strict predecessor. -/
private theorem mem_bottoms {x : α} :
    x ∈ bottoms G ↔ x ∈ sat G ∅ ∧ ∀ e ∈ sat G ∅, ¬strictNeeds G e x :=
  Finset.mem_filter

/-- A top is a live letter that is not a bottom. -/
private theorem mem_tops {x : α} : x ∈ tops G ↔ x ∈ sat G ∅ ∧ x ∉ bottoms G :=
  Finset.mem_sdiff

/-- The bottoms are live letters. -/
private theorem bottoms_subset_sat : bottoms G ⊆ sat G ∅ :=
  Finset.filter_subset _ _

/-- A letter with a live strict predecessor is not a bottom. -/
private theorem notMem_bottoms_of_strictNeeds {e x : α} (he : e ∈ sat G ∅)
    (hex : strictNeeds G e x) : x ∉ bottoms G :=
  fun hx => (mem_bottoms G).mp hx |>.2 e he hex

/-- The strict needs relation is a strict order on the live letters of every gate. -/
private theorem strictOrderOn_strictNeeds : StrictOrderOn (sat G ∅) (strictNeeds G) :=
  strictOrderOn_needs G fun _ _ _ _ => Iff.rfl

/-- **Height two puts every strict predecessor in the bottoms.** A strict predecessor `e` of a
live letter `x` that is not a bottom has a live strict predecessor `d`, and `d < e < x` is a
chain of three. -/
private theorem predSet_subset_bottoms (hG : HeightLE G 2) {x : α} (hx : x ∈ sat G ∅) :
    predSet (sat G ∅) (strictNeeds G) x ⊆ bottoms G := by
  intro e he
  obtain ⟨heL, hex⟩ := mem_predSet.mp he
  refine (mem_bottoms G).mpr ⟨heL, fun d hd h => hG ⟨![d, e, x], ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> assumption
  · have h02 : strictNeeds G d x := (strictOrderOn_strictNeeds G).2 d hd e heL x hx h hex
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

variable {G} (hG : IsLeastGate G) (hi : InterClosed (family (monotone_locallyPersistent G)))
include hG hi

/-- On a YES least gate the letters enabled at the empty set are the bottoms. -/
private theorem two_enabled_empty_iff (x : α) : G.Enabled x ∅ ↔ x ∈ bottoms G := by
  rw [enabled_iff_of_isLeastGate hG hi, mem_bottoms]
  constructor
  · rintro ⟨hx, hsub⟩
    exact ⟨hx, fun e he hex => Finset.notMem_empty e (hsub (mem_predSet.mpr ⟨he, hex⟩))⟩
  · rintro ⟨hx, hb⟩
    exact ⟨hx, fun e he => absurd (mem_predSet.mp he).2 (hb e (mem_predSet.mp he).1)⟩

/-- On a YES least gate of height at most two a letter is enabled at the bottoms exactly when
it is live. -/
private theorem two_enabled_bottoms_iff (h2 : HeightLE G 2) (x : α) :
    G.Enabled x (bottoms G) ↔ x ∈ sat G ∅ := by
  rw [enabled_iff_of_isLeastGate hG hi]
  exact ⟨fun h => h.1, fun hx => ⟨hx, predSet_subset_bottoms G h2 hx⟩⟩

/-- On a YES least gate of height at most two a top `x` is enabled at the bottoms without the
bottom `y` together with the tops without `x` exactly when `y` does not lie below `x`. -/
private theorem two_enabled_search_iff (h2 : HeightLE G 2) {x y : α} (hx : x ∈ tops G)
    (hy : y ∈ bottoms G) :
    G.Enabled x ((bottoms G).erase y ∪ (tops G).erase x) ↔ ¬strictNeeds G y x := by
  have hxL := ((mem_tops G).mp hx).1
  rw [enabled_iff_of_isLeastGate hG hi]
  constructor
  · rintro ⟨-, h⟩ hyx
    rcases Finset.mem_union.mp (h (mem_predSet.mpr ⟨bottoms_subset_sat G hy, hyx⟩)) with h | h
    · exact Finset.notMem_erase y _ h
    · exact ((mem_tops G).mp (Finset.mem_of_mem_erase h)).2 hy
  · intro h
    refine ⟨hxL, fun e he => Finset.mem_union_left _ (Finset.mem_erase.mpr
      ⟨fun hey => h (hey ▸ (mem_predSet.mp he).2), predSet_subset_bottoms G h2 hxL he⟩)⟩

variable {elems : List α} (hall : ∀ x, x ∈ elems)
include hall

/-- On a YES least gate the branch finds the bottoms at the empty set. -/
private theorem mem_twoB_iff (x : α) : x ∈ twoB (oracle G) elems ↔ x ∈ bottoms G := by
  rw [twoB, List.mem_filter, oracle, decide_eq_true_iff, two_enabled_empty_iff hG hi]
  exact and_iff_right (hall x)

/-- On a YES least gate the bottoms of the branch are the bottoms of the order. -/
private theorem toFinset_twoB : (twoB (oracle G) elems).toFinset = bottoms G := by
  ext x
  rw [List.mem_toFinset, mem_twoB_iff hG hi hall]

variable (h2 : HeightLE G 2)
include h2

/-- On a YES least gate of height at most two the branch finds the tops at the bottoms. -/
private theorem mem_twoT_iff (x : α) : x ∈ twoT (oracle G) elems ↔ x ∈ tops G := by
  rw [twoT, List.mem_filter, List.mem_filter, toFinset_twoB hG hi hall, decide_eq_true_iff,
    mem_twoB_iff hG hi hall, oracle, decide_eq_true_iff, mem_tops, and_iff_right (hall x),
    two_enabled_bottoms_iff hG hi h2]
  exact And.comm

/-- On a YES least gate of height at most two the tops of the branch are the tops of the
order. -/
private theorem toFinset_twoT : (twoT (oracle G) elems).toFinset = tops G := by
  ext x
  rw [List.mem_toFinset, mem_twoT_iff hG hi hall h2]

/-- On a YES least gate of height at most two the refused pairs are the pairs of the order. -/
private theorem mem_twoR_iff (x y : α) :
    (x, y) ∈ twoR (oracle G) elems ↔ x ∈ tops G ∧ y ∈ bottoms G ∧ strictNeeds G y x := by
  rw [twoR, List.mem_filter, twoP, decide_eq_true_iff, List.mem_filter, List.mem_product,
    mem_twoT_iff hG hi hall h2, mem_twoB_iff hG hi hall, toFinset_twoB hG hi hall,
    toFinset_twoT hG hi hall h2]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    refine ⟨hx, hy, ?_⟩
    by_contra hyx
    exact h ⟨⟨hx, hy⟩, decide_eq_true ((two_enabled_search_iff hG hi h2 hx hy).mpr hyx)⟩
  · rintro ⟨hx, hy, hyx⟩
    refine ⟨⟨hx, hy⟩, fun ⟨_, h⟩ => ?_⟩
    exact (two_enabled_search_iff hG hi h2 hx hy).mp (of_decide_eq_true h) hyx

/-- On a YES least gate of height at most two the word of the branch holds the live
letters. -/
private theorem toFinset_twoL :
    (twoB (oracle G) elems ++ twoT (oracle G) elems).toFinset = sat G ∅ := by
  ext x
  rw [List.mem_toFinset, List.mem_append, mem_twoB_iff hG hi hall, mem_twoT_iff hG hi hall h2,
    mem_tops]
  constructor
  · rintro (h | h)
    · exact bottoms_subset_sat G h
    · exact h.1
  · intro hx
    by_cases hxB : x ∈ bottoms G
    · exact .inl hxB
    · exact .inr ⟨hx, hxB⟩

/-- On a YES least gate of height at most two the candidate order of the branch is the strict
needs relation on the live letters. -/
private theorem refusedBelow_twoR_iff :
    ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅,
      refusedBelow (twoR (oracle G) elems) e d ↔ e ≠ d ∧ e ∈ needs G d := by
  intro e he d hd
  show (d, e) ∈ twoR (oracle G) elems ↔ strictNeeds G e d
  rw [mem_twoR_iff hG hi hall h2]
  refine ⟨fun h => h.2.2, fun h => ⟨(mem_tops G).mpr ⟨hd, notMem_bottoms_of_strictNeeds G he h⟩,
    predSet_subset_bottoms G h2 hd (mem_predSet.mpr ⟨he, h⟩), h⟩⟩

/-- On a YES least gate of height at most two the gate gives the cover certificate of the
candidate order of the branch. -/
private theorem coverCert_twoBranch :
    CoverCert (twoB (oracle G) elems ++ twoT (oracle G) elems).toFinset
      (refusedBelow (twoR (oracle G) elems)) G := by
  have hlt := refusedBelow_twoR_iff hG hi hall h2
  have hs : StrictOrderOn (twoB (oracle G) elems ++ twoT (oracle G) elems).toFinset
      (refusedBelow (twoR (oracle G) elems)) := by
    rw [toFinset_twoL hG hi hall h2]
    exact strictOrderOn_needs G hlt
  refine coverCert_of_reachable_iff G hs ?_
  rw [toFinset_twoL hG hi hall h2]
  exact reachable_iff_isDown_needs G hi hlt

end TwoRun

/-- **The branch accepts every YES least gate of height at most two.** -/
theorem run_leastTwoBranch {elems : List α} (hall : ∀ x, x ∈ elems) {G : MonotoneGate α}
    [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G) (hY : YesHeightLE G 2) :
    (leastTwoBranch elems).run (oracle G) = true := by
  have hc := coverCert_twoBranch hG hY.1 hall hY.2
  rw [run_twoBranch_eq, run_twoVerify, run_quiet]
  exact ⟨fun x hx => decide_eq_true (hc.1 x (List.mem_toFinset.mpr (List.mem_append_right _ hx))),
    fun x _ _ hx => hc.2.1 x hx⟩

/-- **The exact count.** On a list of `n` distinct letters that holds every letter, against a
YES least gate of height at most two with `b` bottoms and `t` tops, the branch asks exactly
`3 n - 2 b + b t` queries: `n` at the empty set, `n - b` at the bottoms, `b t` search
questions, `t` at the predecessors and `n - b - t` letters at the live letters. -/
theorem cost_leastTwoBranch_eq {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup)
    {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)] (hG : IsLeastGate G)
    (hY : YesHeightLE G 2) :
    (leastTwoBranch elems).cost (oracle G) =
      3 * elems.length - 2 * (bottoms G).card + (bottoms G).card * (tops G).card := by
  obtain ⟨hi, h2⟩ := hY
  have hc := coverCert_twoBranch hG hi hall h2
  have hBnd : (twoB (oracle G) elems).Nodup := hnd.filter _
  have hTnd : (twoT (oracle G) elems).Nodup := (hnd.filter _).filter _
  have hLnd : (twoB (oracle G) elems ++ twoT (oracle G) elems).Nodup :=
    List.nodup_append.mpr ⟨hBnd, hTnd, fun a ha b hb hab =>
      notMem_twoB_of_mem_twoT _ hb (hab ▸ ha)⟩
  have hb : (twoB (oracle G) elems).length = (bottoms G).card := by
    rw [← List.toFinset_card_of_nodup hBnd, toFinset_twoB hG hi hall]
  have ht : (twoT (oracle G) elems).length = (tops G).card := by
    rw [← List.toFinset_card_of_nodup hTnd, toFinset_twoT hG hi hall h2]
  have hF := length_filter_notMem_add hall hnd hBnd
  have hQ := length_filter_notMem_add hall hnd hLnd
  have hquiet : (quiet ∅ (twoB (oracle G) elems ++ twoT (oracle G) elems).toFinset elems).cost
      (oracle G) = (elems.filter fun x =>
        decide (x ∉ twoB (oracle G) elems ++ twoT (oracle G) elems)).length := by
    rw [cost_quiet_eq _ _ _ _ fun x _ _ hx => decide_eq_false (hc.2.1 x hx)]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp
  rw [cost_twoBranch_eq_sum, cost_twoVerify _ _ _ _ _ fun x hx => decide_eq_true
      (hc.1 x (List.mem_toFinset.mpr (List.mem_append_right _ hx))),
    hquiet, List.length_product, hb, ht, Nat.mul_comm (tops G).card (bottoms G).card]
  rw [hb] at hF
  rw [List.length_append, hb, ht] at hQ
  generalize (bottoms G).card * (tops G).card = m
  omega

/-- **The height-two recognizer for least gates decides every gate.** -/
theorem leastTwoRecognize_decides {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) : Decides (leastTwoRecognize elems) :=
  acceptElse_decides (leastTwoBranch_sound hall) (peelRecognize_decides hall hnd)

/-- The arithmetic of the bound, before the recognizer that uses it: with `b + t ≤ n`,
`3 n - 2 b + b t ≤ 3 n + ⌊(n - 2)² / 4⌋`. -/
private theorem two_count_le {n b t : ℕ} (hbt : b + t ≤ n) :
    3 * n - 2 * b + b * t ≤ 3 * n + (n - 2) ^ 2 / 4 := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · have : b * t ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
  have hbs : b + s ≤ n - 2 := by omega
  have h4 : b * s * 4 ≤ (n - 2) ^ 2 := by
    have h1 : (b + s) * (b + s) ≤ (n - 2) * (n - 2) := Nat.mul_le_mul hbs hbs
    have h2 : 4 * (b * s) ≤ (b + s) * (b + s) := by
      zify
      nlinarith [sq_nonneg ((b : ℤ) - s)]
    rw [sq]
    omega
  have h5 : b * s ≤ (n - 2) ^ 2 / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr h4
  rw [Nat.mul_add]
  omega

/-- **The upper bound on YES least gates of height at most two.** On a list of `n` distinct
letters that holds every letter, the recognizer asks at most `3 n + ⌊(n - 2)² / 4⌋` queries
against every YES least gate of height at most two. -/
theorem cost_leastTwoRecognize_le {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) {G : MonotoneGate α} [∀ x s, Decidable (G.Enabled x s)]
    (hG : IsLeastGate G) (hY : YesHeightLE G 2) :
    (leastTwoRecognize elems).cost (oracle G) ≤
      3 * elems.length + (elems.length - 2) ^ 2 / 4 := by
  rw [leastTwoRecognize, cost_acceptElse_of_accept _ _ (run_leastTwoBranch hall hG hY),
    cost_leastTwoBranch_eq hall hnd hG hY]
  have hn : elems.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext x
    simp [hall x]
  rw [hn]
  exact two_count_le (card_bottoms_add_card_tops_le G)

end TwoBranch

/-- **The arithmetic of the bound.** With `b + t ≤ n`, `3 n - 2 b + b t ≤ 3 n + ⌊(n - 2)² / 4⌋`:
if `t ≥ 2`, then `b t - 2 b = b (t - 2)` and `b + (t - 2) ≤ n - 2`. -/
theorem height_two_least_count_le {n b t : ℕ} (hbt : b + t ≤ n) :
    3 * n - 2 * b + b * t ≤ 3 * n + (n - 2) ^ 2 / 4 := by
  exact two_count_le hbt

/-- **The upper bound on a finite alphabet.** On every finite alphabet of `n` letters some
algorithm decides every monotone gate and asks at most `3 n + ⌊(n - 2)² / 4⌋` queries on
every YES least gate of height at most two. -/
theorem exists_least_height_two_recognizer (α : Type*) [DecidableEq α] [Fintype α] :
    ∃ q : Query α Bool, Decides q ∧
      ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], IsLeastGate G →
        YesHeightLE G 2 →
          q.cost (oracle G) ≤ 3 * Fintype.card α + (Fintype.card α - 2) ^ 2 / 4 := by
  have hall : ∀ x : α, x ∈ (Finset.univ : Finset α).toList :=
    fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  refine ⟨leastTwoRecognize Finset.univ.toList,
    leastTwoRecognize_decides hall (Finset.nodup_toList _), fun G _ hG hY => ?_⟩
  have := cost_leastTwoRecognize_le hall (Finset.nodup_toList _) hG hY
  rwa [Finset.length_toList, Finset.card_univ] at this

/-- **Acceptance of height-two YES least gates, both sides.** On
`Fin (n - n / 2) ⊕ Fin (n / 2)`, an alphabet of `n ≥ 6` letters, some algorithm that decides
every monotone gate asks at most `3 n + ⌊(n - 2)² / 4⌋` queries on every YES least gate of
height at most two, and every algorithm that decides least gates asks at least
`⌊(n + 1)² / 4⌋` on some such gate. Since deciding every gate implies deciding least gates,
both the least value over deciding algorithms and over least-gate deciders lie between. -/
theorem acceptance_height_two_least (n : ℕ) (hn : 6 ≤ n) :
    (∃ q : Query (Fin (n - n / 2) ⊕ Fin (n / 2)) Bool, Decides q ∧
      ∀ (G : MonotoneGate (Fin (n - n / 2) ⊕ Fin (n / 2))) [∀ x s, Decidable (G.Enabled x s)],
        IsLeastGate G → YesHeightLE G 2 → q.cost (oracle G) ≤ 3 * n + (n - 2) ^ 2 / 4) ∧
    ∀ q : Query (Fin (n - n / 2) ⊕ Fin (n / 2)) Bool, DecidesLeast q →
      ∃ (G : MonotoneGate (Fin (n - n / 2) ⊕ Fin (n / 2)))
        (_ : ∀ x s, Decidable (G.Enabled x s)),
        IsLeastGate G ∧ YesHeightLE G 2 ∧ (n + 1) ^ 2 / 4 ≤ q.cost (oracle G) := by
  refine ⟨?_, fun q hq => exists_cost_ge_least_sharp n hn hq⟩
  have h := exists_least_height_two_recognizer (Fin (n - n / 2) ⊕ Fin (n / 2))
  rw [card_alphabet] at h
  exact h

end Minerva.Order.PosetRecognitionLeast

/-- info: 'Minerva.Order.PosetRecognitionLeast.IsLeastGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.IsLeastGate

/-- info: 'Minerva.Order.PosetRecognitionLeast.DecidesLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.DecidesLeast

/-- info: 'Minerva.Order.PosetRecognitionLeast.decidesLeast_of_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.decidesLeast_of_decides

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastOf

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastOf_decidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastOf_decidable

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastOf_enabled_iff_leastGate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastOf_enabled_iff_leastGate

/-- info: 'Minerva.Order.PosetRecognitionLeast.enabled_of_leastOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.enabled_of_leastOf

/-- info: 'Minerva.Order.PosetRecognitionLeast.reachable_leastOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.reachable_leastOf_iff

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_leastOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_leastOf

/-- info: 'Minerva.Order.PosetRecognitionLeast.eq_of_isLeastGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.eq_of_isLeastGate

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_iff_eq_leastOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_iff_eq_leastOf

/-- info: 'Minerva.Order.PosetRecognitionLeast.run_leastOf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.run_leastOf_iff

/-- info: 'Minerva.Order.PosetRecognitionLeast.enabled_iff_of_isLeastGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.enabled_iff_of_isLeastGate

/-- info: 'Minerva.Order.PosetRecognitionLeast.rejectAfter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.rejectAfter

/-- info: 'Minerva.Order.PosetRecognitionLeast.run_rejectAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.run_rejectAfter

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_rejectAfter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_rejectAfter

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_rejectAfter_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_rejectAfter_le

/-- info: 'Minerva.Order.PosetRecognitionLeast.rejectAfter_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.rejectAfter_sound

/-- info: 'Minerva.Order.PosetRecognitionLeast.decidesLeast_rejectAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.decidesLeast_rejectAfter

/-- info: 'Minerva.Order.PosetRecognitionLeast.acceptElse_decidesLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.acceptElse_decidesLeast

/-- info: 'Minerva.Order.PosetRecognitionLeast.bigPeelOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.bigPeelOne

/-- info: 'Minerva.Order.PosetRecognitionLeast.bigPeel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.bigPeel

/-- info: 'Minerva.Order.PosetRecognitionLeast.allPositive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.allPositive

/-- info: 'Minerva.Order.PosetRecognitionLeast.predChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.predChecks

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastCore

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastRecognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastRecognize

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastCore_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastCore_sound

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastRecognize_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastRecognize_sound

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_leastRecognize_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_leastRecognize_le

/-- info: 'Minerva.Order.PosetRecognitionLeast.run_leastCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.run_leastCore

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_leastCore_add_card_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_leastCore_add_card_covers

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_leastCore_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_leastCore_le

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastCore_decidesLeast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastCore_decidesLeast

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastRecognize_decidesLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastRecognize_decidesLeast

/-- info: 'Minerva.Order.PosetRecognitionLeast.exists_least_recognizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.exists_least_recognizer

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastRecognize_not_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastRecognize_not_decides

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_base

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_alt

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_altFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_altFree

/-- info: 'Minerva.Order.PosetRecognitionLeast.isLeastGate_altDep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.isLeastGate_altDep

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_ge_of_decidesLeast_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_ge_of_decidesLeast_sharp

/-- info: 'Minerva.Order.PosetRecognitionLeast.heightLE_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.heightLE_base

/-- info: 'Minerva.Order.PosetRecognitionLeast.yesHeightLE_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.yesHeightLE_base

/-- info: 'Minerva.Order.PosetRecognitionLeast.exists_cost_ge_least_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.exists_cost_ge_least_sharp

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastTwoVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastTwoVerify

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastTwoBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastTwoBranch

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastTwoRecognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastTwoRecognize

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastTwoBranch_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastTwoBranch_sound

/-- info: 'Minerva.Order.PosetRecognitionLeast.run_leastTwoBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.run_leastTwoBranch

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_leastTwoBranch_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_leastTwoBranch_eq

/-- info: 'Minerva.Order.PosetRecognitionLeast.leastTwoRecognize_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.leastTwoRecognize_decides

/-- info: 'Minerva.Order.PosetRecognitionLeast.cost_leastTwoRecognize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.cost_leastTwoRecognize_le

/-- info: 'Minerva.Order.PosetRecognitionLeast.height_two_least_count_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.height_two_least_count_le

/-- info: 'Minerva.Order.PosetRecognitionLeast.exists_least_height_two_recognizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.exists_least_height_two_recognizer

/-- info: 'Minerva.Order.PosetRecognitionLeast.acceptance_height_two_least' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionLeast.acceptance_height_two_least
