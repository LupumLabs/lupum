import Minerva.Order.PosetRecognitionCertificates

/-!
# Acceptance of height-two poset antimatroids from gate queries

The question. `PosetRecognitionQueries` proves that a deciding algorithm asks at least
`2 ⌊(n - 1)² / 4⌋` queries against some hybrid gate, and `PosetRecognitionCertificates` that
`peelRecognize` decides with at most `n (n + 5) / 2 + ⌊n² / 4⌋` queries on every gate. Write
`A_h(n)` for the least, over algorithms that decide every monotone gate on `n` letters, of the
largest number of queries on a YES gate whose order has height at most `h`. A branch that reads
the two layers of the order accepts every YES gate of height at most two within
`3 n + 2 ⌊(n - 1)² / 4⌋` queries, and the hybrid gates have height two, so
`2 ⌊(n - 1)² / 4⌋ ≤ A₂(n) ≤ 3 n + 2 ⌊(n - 1)² / 4⌋`. This module proves that sandwich.

What the module owns:

* height: `HeightLE G h`, no `h + 1` live letters each strictly needed by every later one;
  `YesHeightLE G h`, a YES gate of height at most `h`; `bottoms G`, the minimal live
  letters, and `tops G`, the other live letters;
* branches: `SoundBranch q`, an answer `true` is correct on every monotone gate and `false`
  is no verdict (`soundBranch_of_decides`); `acceptElse branch fallback` runs the fallback
  when the branch does not accept (`cost_acceptElse`, `run_acceptElse_of_accept`); it decides
  when the branch is sound and the fallback decides (`acceptElse_decides`), on an accepted
  gate it asks the branch's queries only (`cost_acceptElse_of_accept`), and it keeps
  soundness and certification (`acceptElse_sound`, `acceptElse_certified`);
* the height-two branch `heightTwoBranch`: the bottoms at the empty set, the tops at the
  bottoms (`positives`), each top at the bottoms without each bottom, then the cover
  certificate of the candidate order of the refused pairs (`refusedBelow`, `heightTwoVerify`,
  `coverZeros`); it is sound on every gate (`heightTwoBranch_sound`), accepts every YES gate
  of height at most two (`run_heightTwoBranch`) with exactly `3 n - 2 b + b t + c` queries
  (`cost_heightTwoBranch_eq`), where `c ≤ b t` (`card_covers_le_of_heightLE`) and
  `b + t ≤ n` (`card_bottoms_add_card_tops_le`), and asks only at certified sets against
  every oracle (`heightTwoBranch_certified`); with `peelRecognize` as the fallback
  (`heightTwoRecognize`) it decides (`heightTwoRecognize_decides`) within
  `3 n + 2 ⌊(n - 1)² / 4⌋` queries on those gates (`height_two_count_le`,
  `cost_heightTwoRecognize_le`, `exists_height_two_recognizer`), and stays certified
  (`heightTwoRecognize_certified`);
* the lower side: hybrid gates are YES gates of height at most two (`heightLE_hybGate`,
  `yesHeightLE_hybGate`), so the hybrid bound is a bound on them
  (`cost_ge_of_decides_height_two`, `exists_yes_height_two_cost_ge`); both sides on one
  alphabet of `n` letters (`acceptance_height_two`).

Why the branch is sound. A refused pair joins a top to a bottom, and no letter is both, so
the candidate order is a strict order whatever the answers were. When every check passes the
gate gives its cover certificate: a bottom was enabled at the empty set, a top at its
candidate predecessors, every letter outside the word is refused at the word, and every cover
zero holds; the family is the down-sets of the candidate (`interClosed_of_coverCert`).

Why the branch accepts. Under intersection closure the reachable sets are the down-sets of
the strict needs relation, and a live letter is enabled at a reachable set without it exactly
when its strict predecessors lie inside. So the letters enabled at the empty set are the
bottoms. Under height at most two every strict predecessor of a live letter is a bottom, so
the other letters enabled at the bottoms are the tops, and a top is refused at the bottoms
without `y` exactly when `y` lies below it. The candidate order is then the strict needs
relation on the live letters, and the gate gives its certificate
(`coverCert_of_reachable_iff`).

Why the count. On a list of `n` distinct letters the branch asks `n` queries at the empty
set, `n - b` at the bottoms, `b t` at the bottoms without one, `t` at the predecessors, `c`
cover zeros and `n - b - t` at the live letters; on a YES gate every letter outside the word
is refused, so the last check never stops early. Every cover joins a bottom to a top, so
`c ≤ b t`, and if `t ≥ 1` then `b t + c - 2 b ≤ 2 b (t - 1) ≤ 2 b (n - 1 - b)`, which is at
most `2 ⌊(n - 1)² / 4⌋`.

Why the branch is certified. It asks at the empty set, then at subsets of the bottoms, which
the positive answers at the empty set make reachable. A cover zero for the bottom `y` asks at
the bottoms without `y` with the tops that were positive there, and the last check asks at the
bottoms with the tops; the positive answers of the second and third steps make these sets
reachable. No property of the oracle is used.

Non-claims. `A_h(n)` is not a Lean definition; the two sides are stated separately. The bound
`3 n + 2 ⌊(n - 1)² / 4⌋` is on YES gates of height at most two only: on other gates the
recognizer pays the branch and then the fallback. No answer is cached. The bounds over all
gates are unchanged: the lower bound `2 ⌊(n - 1)² / 4⌋` and the upper bound of
`peelRecognize` are those of the two earlier modules. Nothing is stated about YES gates of
height three or more, and the gap between the two sides of the sandwich, `3 n`, is not closed.

Citations. The branch, its soundness, acceptance, count and certification follow the paper
argument for orders of height two, mechanized here; the count is also the two-layer case of a
paper analysis of YES gates layer by layer. The lower side is the hybrid bound of
`PosetRecognitionQueries`, applied to its own gates.
-/

namespace Minerva.Order.PosetRecognitionAcceptance

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
  MinervaOrder.CanonicalWords MinervaOrder.FencePosetCriterion
open Minerva.Order.PosetRecognition Minerva.Order.PosetRecognitionQueries
  Minerva.Order.PosetRecognitionCertificates
open scoped List

/-! ## The height of a YES gate -/

section Height

variable {α : Type*} [DecidableEq α] [Fintype α]
variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

/-- **Height.** The order of `G` has height at most `h`: there are no `h + 1` live letters such
that each is strictly needed by every later one. -/
def HeightLE (h : ℕ) : Prop :=
  ¬∃ c : Fin (h + 1) → α, (∀ i, c i ∈ sat G ∅) ∧ ∀ i j, i < j → strictNeeds G (c i) (c j)

/-- **A YES gate of height at most `h`.** The reachable family of `G` is closed under
intersection, and its order has height at most `h`. -/
def YesHeightLE (h : ℕ) : Prop :=
  InterClosed (family (monotone_locallyPersistent G)) ∧ HeightLE G h

/-- The bottoms of the order of `G`: the live letters that strictly need no live letter. -/
def bottoms : Finset α :=
  (sat G ∅).filter fun x => ∀ e ∈ sat G ∅, ¬strictNeeds G e x

/-- The tops of the order of `G`: the live letters that are not bottoms. Under height at most
two they form the second layer. -/
def tops : Finset α := sat G ∅ \ bottoms G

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

/-- Subsets of the bottoms are down-sets of the strict needs relation. -/
private theorem isDown_of_subset_bottoms {S : Finset α} (hS : S ⊆ bottoms G) :
    IsDown (sat G ∅) (strictNeeds G) S :=
  ⟨hS.trans (bottoms_subset_sat G), fun _ hz _ hy hyz =>
    absurd hyz (((mem_bottoms G).mp (hS hz)).2 _ hy)⟩

/-- A dead letter is enabled at no reachable set without it. -/
private theorem not_enabled_of_notMem_sat {d : α} (hd : d ∉ sat G ∅) {S : Finset α}
    (hS : Reachable G.Enabled S) (hdS : d ∉ S) : ¬G.Enabled d S := fun hen =>
  hd (subset_sat G ∅ (Reachable.insert hS hdS hen) (Finset.disjoint_empty_right _)
    (Finset.mem_insert_self d S))

variable {G} (hi : InterClosed (family (monotone_locallyPersistent G)))
include hi

/-- Under intersection closure the reachable sets are the down-sets of the strict needs
relation. -/
private theorem reachable_iff_isDown_strictNeeds (S : Finset α) :
    Reachable G.Enabled S ↔ IsDown (sat G ∅) (strictNeeds G) S :=
  reachable_iff_isDown_needs G hi (fun _ _ _ _ => Iff.rfl) S

/-- **The least enabling set.** Under intersection closure a live letter `x` is enabled at a
reachable set without it exactly when its strict predecessors lie inside. -/
private theorem enabled_iff_predSet_subset {x : α} (hx : x ∈ sat G ∅) {S : Finset α}
    (hS : Reachable G.Enabled S) (hxS : x ∉ S) :
    G.Enabled x S ↔ predSet (sat G ∅) (strictNeeds G) x ⊆ S := by
  obtain ⟨P, hP, hxP, -, hpr, hneeds⟩ :=
    needs_eq_insert_principal G hi ((live_iff_mem_sat G x).mpr hx)
  have hEq : predSet (sat G ∅) (strictNeeds G) x = P := by
    ext e
    rw [mem_predSet]
    constructor
    · rintro ⟨-, hne, he⟩
      rw [hneeds] at he
      exact (Finset.mem_insert.mp he).resolve_left hne
    · intro he
      refine ⟨subset_sat G ∅ hP (Finset.disjoint_empty_right _) he,
        fun h => hxP (h ▸ he), ?_⟩
      rw [hneeds]
      exact Finset.mem_insert_of_mem he
  rw [hEq]
  exact hpr S hS hxS

/-- Under intersection closure the letters enabled at the empty set are the bottoms. -/
private theorem enabled_empty_iff (x : α) : G.Enabled x ∅ ↔ x ∈ bottoms G := by
  constructor
  · intro h
    have hx : x ∈ sat G ∅ := subset_sat G ∅ (Reachable.insert Reachable.empty
      (Finset.notMem_empty x) h) (Finset.disjoint_empty_right _) (Finset.mem_insert_self x ∅)
    have hsub := (enabled_iff_predSet_subset hi hx Reachable.empty (Finset.notMem_empty x)).mp h
    exact (mem_bottoms G).mpr
      ⟨hx, fun e he hex => Finset.notMem_empty e (hsub (mem_predSet.mpr ⟨he, hex⟩))⟩
  · intro h
    obtain ⟨hx, hb⟩ := (mem_bottoms G).mp h
    refine (enabled_iff_predSet_subset hi hx Reachable.empty (Finset.notMem_empty x)).mpr ?_
    intro e he
    obtain ⟨heL, hex⟩ := mem_predSet.mp he
    exact absurd hex (hb e heL)

/-- Under intersection closure and height at most two, a letter that is not a bottom is
enabled at the bottoms exactly when it is live. -/
private theorem enabled_bottoms_iff (hG : HeightLE G 2) {x : α} (hxB : x ∉ bottoms G) :
    G.Enabled x (bottoms G) ↔ x ∈ sat G ∅ := by
  have hB := (reachable_iff_isDown_strictNeeds hi _).mpr (isDown_of_subset_bottoms G subset_rfl)
  constructor
  · intro h
    by_contra hx
    exact not_enabled_of_notMem_sat G hx hB hxB h
  · intro hx
    exact (enabled_iff_predSet_subset hi hx hB hxB).mpr (predSet_subset_bottoms G hG hx)

/-- Under intersection closure and height at most two, a live letter `x` that is not a bottom
is refused at the bottoms without the bottom `y` exactly when `y` lies strictly below `x`. -/
private theorem enabled_erase_iff (hG : HeightLE G 2) {x y : α} (hx : x ∈ sat G ∅)
    (hxB : x ∉ bottoms G) (hy : y ∈ bottoms G) :
    G.Enabled x ((bottoms G).erase y) ↔ ¬strictNeeds G y x := by
  have hS := (reachable_iff_isDown_strictNeeds hi _).mpr
    (isDown_of_subset_bottoms G (Finset.erase_subset y (bottoms G)))
  have hxS : x ∉ (bottoms G).erase y := fun h => hxB (Finset.mem_of_mem_erase h)
  rw [enabled_iff_predSet_subset hi hx hS hxS]
  constructor
  · intro h hyx
    exact Finset.notMem_erase y _ (h (mem_predSet.mpr ⟨bottoms_subset_sat G hy, hyx⟩))
  · intro h e he
    exact Finset.mem_erase.mpr
      ⟨fun hey => h (hey ▸ (mem_predSet.mp he).2), predSet_subset_bottoms G hG hx he⟩

end Height

/-! ## Branches and fallbacks -/

section Branches

variable {α : Type*}

/-- **Branch, then fallback.** Run the branch; accept if it accepts, and otherwise run the
fallback from the start. -/
def acceptElse (branch fallback : Query α Bool) : Query α Bool :=
  branch.bind fun b => if b then .done true else fallback

/-- The queries of branch-then-fallback: those of the branch, and those of the fallback when
the branch does not accept. -/
theorem cost_acceptElse (o : α → Finset α → Bool) (branch fallback : Query α Bool) :
    (acceptElse branch fallback).cost o =
      branch.cost o + if branch.run o = true then 0 else fallback.cost o := by
  rw [acceptElse, Query.cost_bind]
  cases branch.run o <;> rfl

/-- When the branch accepts, branch-then-fallback accepts. -/
theorem run_acceptElse_of_accept (o : α → Finset α → Bool) {branch : Query α Bool}
    (fallback : Query α Bool) (h : branch.run o = true) :
    (acceptElse branch fallback).run o = true := by
  rw [acceptElse, Query.run_bind, h]
  rfl

/-- When the branch accepts, branch-then-fallback asks exactly the branch's queries. -/
theorem cost_acceptElse_of_accept (o : α → Finset α → Bool) {branch : Query α Bool}
    (fallback : Query α Bool) (h : branch.run o = true) :
    (acceptElse branch fallback).cost o = branch.cost o := by
  rw [cost_acceptElse, if_pos h, Nat.add_zero]

variable [DecidableEq α]

/-- **A sound branch.** Against every monotone gate, an answer `true` is correct: the
reachable family is closed under intersection. An answer `false` is no verdict. -/
def SoundBranch (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
    q.run (oracle G) = true → InterClosed (family (monotone_locallyPersistent G))

/-- An algorithm that decides is a sound branch. -/
theorem soundBranch_of_decides {q : Query α Bool} (hq : Decides q) : SoundBranch q :=
  fun G _ h => (hq G).mp h

/-- **Branch, then fallback, decides.** A sound branch followed by a deciding fallback
decides. -/
theorem acceptElse_decides {branch fallback : Query α Bool} (hb : SoundBranch branch)
    (hf : Decides fallback) : Decides (acceptElse branch fallback) := by
  intro G _
  rw [acceptElse, Query.run_bind]
  cases h : branch.run (oracle G)
  · exact hf G
  · exact ⟨fun _ => hb G h, fun _ => rfl⟩

/-- A sound branch followed by a sound branch is a sound branch, so branches chain. -/
theorem acceptElse_sound {branch fallback : Query α Bool} (hb : SoundBranch branch)
    (hf : SoundBranch fallback) : SoundBranch (acceptElse branch fallback) := by
  intro G _ hrun
  rw [acceptElse, Query.run_bind] at hrun
  cases h : branch.run (oracle G)
  · rw [h] at hrun
    exact hf G hrun
  · exact hb G h

/-- Branch-then-fallback is certified against an oracle when the branch and the fallback are,
each from no known answer. -/
theorem acceptElse_certified (o : α → Finset α → Bool) {branch fallback : Query α Bool}
    (hb : Certified o [] branch) (hf : Certified o [] fallback) :
    Certified o [] (acceptElse branch fallback) := by
  rw [acceptElse, certified_bind]
  refine ⟨hb, ?_⟩
  cases branch.run o
  · exact certified_mono o fallback (fun e he => absurd he List.not_mem_nil) hf
  · trivial

end Branches

/-! ## The height-two branch -/

section Program

variable {α : Type*} [DecidableEq α]

/-- Ask, for each element `i` of the list, the letter `x i` at the set `S i`; the value is the
list of the elements answered positively, in order. -/
def positives {ι : Type*} (x : ι → α) (S : ι → Finset α) : List ι → Query α (List ι)
  | [] => .done []
  | i :: is => .ask (x i) (S i) fun b =>
      (positives x S is).bind fun r => .done (if b then i :: r else r)

/-- The cover zeros of the certificate of `lt` on the word `w`: for every cover `y ⋖ x`, ask
`x` at the letters of the word without the up-set of `y`. True when every answer is
negative. -/
def coverZeros (lt : α → α → Prop) [DecidableRel lt] (w : List α) : Query α Bool :=
  Query.allOf (fun p => .ask p.2 (w.toFinset \ upSet w.toFinset lt p.1) fun b => .done !b)
    (coverList lt w)

/-- The candidate order read off a list of refused pairs: `y` lies below `x` when `(x, y)` is
in the list. -/
def refusedBelow (R : List (α × α)) (y x : α) : Prop := (x, y) ∈ R

/-- The candidate order of refused pairs is decidable. -/
instance refusedBelow_decidable (R : List (α × α)) : DecidableRel (refusedBelow R) :=
  fun y x => inferInstanceAs (Decidable ((x, y) ∈ R))

/-- **VERIFY of the height-two branch.** For a candidate order `lt` on the word `w` of the
bottoms and the tops `T`: ask every top at its candidate predecessors, ask every cover zero,
and ask every letter of `elems` outside `w` at `w`. True when every answer agrees with the
cover certificate. The bottoms are not asked again: they were positive at the empty set. -/
def heightTwoVerify (elems w T : List α) (lt : α → α → Prop) [DecidableRel lt] :
    Query α Bool :=
  (Query.allOf (fun x => .ask x (predSet w.toFinset lt x) .done) T).bind fun a =>
    (coverZeros lt w).bind fun c =>
      (quiet ∅ w.toFinset elems).bind fun d => .done (a && c && d)

/-- **The height-two branch** (packet, "A broader height-two barrier"). Ask every letter
at the empty set; the positive letters are the bottoms `B`. Ask every other letter at `B`; the
positive letters are the tops `T`. For every top `x` and bottom `y`, ask `x` at `B` without
`y`; the refused pairs put `y` below `x`. Then verify the cover certificate of this candidate
order on `B ++ T`. The answer `true` accepts; `false` is no verdict. -/
def heightTwoBranch (elems : List α) : Query α Bool :=
  (positives id (fun _ => ∅) elems).bind fun B =>
    (positives id (fun _ => B.toFinset) (elems.filter fun x => decide (x ∉ B))).bind fun T =>
      (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)).bind fun P =>
        heightTwoVerify elems (B ++ T) T
          (refusedBelow ((T ×ˢ B).filter fun p => decide (p ∉ P)))

/-- **The height-two recognizer.** The height-two branch, with `peelRecognize` as the
fallback. -/
def heightTwoRecognize (elems : List α) : Query α Bool :=
  acceptElse (heightTwoBranch elems) (peelRecognize elems)

section Unfold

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

omit [DecidableEq α] in
/-- A conjunction of single queries asks one query per element of the list. -/
private theorem cost_allOf_eq {ι : Type*} (f : ι → Query α Bool) (hf : ∀ i, (f i).cost o = 1) :
    ∀ is : List ι, (Query.allOf f is).cost o = is.length
  | [] => rfl
  | i :: is => by
    rw [Query.allOf, Query.cost_bind, Query.cost_bind, hf i, cost_allOf_eq f hf is,
      Query.cost_done, List.length_cons]
    omega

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

/-- The answer of VERIFY of the height-two branch: every predecessor answer positive, every
cover answer negative, and `quiet` passes. -/
private theorem run_heightTwoVerify (elems w T : List α) (lt : α → α → Prop) [DecidableRel lt] :
    (heightTwoVerify elems w T lt).run o = true ↔
      (∀ x ∈ T, o x (predSet w.toFinset lt x) = true) ∧
        (∀ p ∈ covers w.toFinset lt, o p.2 (w.toFinset \ upSet w.toFinset lt p.1) = false) ∧
          (quiet ∅ w.toFinset elems).run o = true := by
  simp only [heightTwoVerify, coverZeros, Query.run_bind, Query.run, Query.run_allOf,
    Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', mem_coverList, and_assoc]

/-- The queries of VERIFY of the height-two branch: one per top, one per cover, and those of
`quiet`. -/
private theorem cost_heightTwoVerify (elems w T : List α) (lt : α → α → Prop)
    [DecidableRel lt] :
    (heightTwoVerify elems w T lt).cost o =
      T.length + ((coverList lt w).length + (quiet ∅ w.toFinset elems).cost o) := by
  simp only [heightTwoVerify, coverZeros, Query.cost_bind, Query.cost_done, Nat.add_zero]
  rw [cost_allOf_eq o _ (fun _ => rfl), cost_allOf_eq o _ (fun _ => rfl)]

/-- The bottoms found by the branch: the letters positive at the empty set. -/
private def brB (elems : List α) : List α := elems.filter fun x => o x ∅

/-- The tops found by the branch: the other letters positive at the bottoms. -/
private def brT (elems : List α) : List α :=
  (elems.filter fun x => decide (x ∉ brB o elems)).filter fun x => o x (brB o elems).toFinset

/-- The pairs of a top and a bottom at which the top is positive without the bottom. -/
private def brP (elems : List α) : List (α × α) :=
  (brT o elems ×ˢ brB o elems).filter fun p => o p.1 ((brB o elems).toFinset.erase p.2)

/-- The refused pairs: the candidate order of the branch. -/
private def brR (elems : List α) : List (α × α) :=
  (brT o elems ×ˢ brB o elems).filter fun p => decide (p ∉ brP o elems)

/-- The value of the branch is that of its VERIFY on the bottoms, the tops and the refused
pairs. -/
private theorem run_heightTwoBranch_eq (elems : List α) :
    (heightTwoBranch elems).run o =
      (heightTwoVerify elems (brB o elems ++ brT o elems) (brT o elems)
        (refusedBelow (brR o elems))).run o := by
  simp only [heightTwoBranch, Query.run_bind, run_positives]
  rfl

/-- The queries of the branch: every letter at the empty set, the other letters at the
bottoms, every pair of a top and a bottom, and VERIFY. -/
private theorem cost_heightTwoBranch_eq_sum (elems : List α) :
    (heightTwoBranch elems).cost o =
      elems.length + ((elems.filter fun x => decide (x ∉ brB o elems)).length +
        ((brT o elems ×ˢ brB o elems).length +
          (heightTwoVerify elems (brB o elems ++ brT o elems) (brT o elems)
            (refusedBelow (brR o elems))).cost o)) := by
  simp only [heightTwoBranch, Query.cost_bind, run_positives, cost_positives]
  rfl

/-- A top is not a bottom. -/
private theorem notMem_brB_of_mem_brT {elems : List α} {x : α} (hx : x ∈ brT o elems) :
    x ∉ brB o elems := by
  have := (List.mem_filter.mp (List.mem_filter.mp hx).1).2
  simpa using this

/-- A refused pair is a top and a bottom. -/
private theorem mem_brR {elems : List α} {x y : α} (h : (x, y) ∈ brR o elems) :
    x ∈ brT o elems ∧ y ∈ brB o elems :=
  List.mem_product.mp (List.mem_filter.mp h).1

end Unfold

section Certify

variable (o : α → Finset α → Bool)

/-- Reachability for the least gate of the known answers survives more known answers. -/
private theorem reachable_leastGate_mono {pos pos₂ : List (α × Finset α)}
    (h : ∀ e ∈ pos, e ∈ pos₂) {S : Finset α} (hS : Reachable (leastGate pos).Enabled S) :
    Reachable (leastGate pos₂).Enabled S :=
  reachable_of_imp (fun _ _ ⟨U, hU, hUT⟩ => ⟨U, h _ hU, hUT⟩) hS

/-- A reachable set for the least gate grows to a larger set when every added letter has a
known positive answer at a subset of the first set. -/
private theorem reachable_leastGate_of_known {pos : List (α × Finset α)} {S₀ S : Finset α}
    (h0 : Reachable (leastGate pos).Enabled S₀) (hsub : S₀ ⊆ S)
    (h : ∀ z ∈ S, z ∉ S₀ → ∃ U, (z, U) ∈ pos ∧ U ⊆ S₀) :
    Reachable (leastGate pos).Enabled S := by
  have := reachable_union_enabled (leastGate pos) h0 (S \ S₀) fun z hz =>
    h z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2
  rwa [Finset.union_sdiff_of_subset hsub] at this

/-- `positives` is certified when every set it asks at is reachable for the least gate of the
known answers. -/
private theorem certified_positives {ι : Type*} (x : ι → α) (S : ι → Finset α) :
    ∀ (is : List ι) (pos : List (α × Finset α)),
      (∀ i ∈ is, Reachable (leastGate pos).Enabled (S i)) → Certified o pos (positives x S is)
  | [], _, _ => trivial
  | i :: is, pos, h => by
    refine ⟨h i List.mem_cons_self, ?_⟩
    rw [certified_bind]
    refine ⟨certified_positives x S is _ fun j hj =>
      reachable_leastGate_mono (fun e he => ?_) (h j (List.mem_cons_of_mem i hj)), trivial⟩
    split
    · exact List.mem_cons_of_mem _ he
    · exact he

omit [DecidableEq α] in
/-- After `positives`, every positive answer that it received is known. -/
private theorem mem_knownAfter_positives {ι : Type*} (x : ι → α) (S : ι → Finset α) :
    ∀ (is : List ι) (pos : List (α × Finset α)) {i : ι}, i ∈ is → o (x i) (S i) = true →
      (x i, S i) ∈ knownAfter o pos (positives x S is)
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | j :: is, pos, i, hi, ho => by
    simp only [positives, knownAfter, knownAfter_bind]
    rcases List.mem_cons.mp hi with rfl | hi
    · refine mem_knownAfter o _ _ ?_
      rw [if_pos ho]
      exact List.mem_cons_self
    · exact mem_knownAfter_positives x S is _ hi ho

/-- `quiet` is certified when the set it asks at is reachable for the least gate of the known
answers. -/
private theorem certified_quiet (K S : Finset α) :
    ∀ (cs : List α) (pos : List (α × Finset α)), Reachable (leastGate pos).Enabled S →
      Certified o pos (quiet K S cs)
  | [], _, _ => trivial
  | x :: cs, pos, h => by
    rw [quiet]
    split
    · exact certified_quiet K S cs pos h
    · refine ⟨h, ?_⟩
      cases o x S
      · exact certified_quiet K S cs pos h
      · trivial

/-- **VERIFY of the branch is certified.** When the known answers hold every bottom at the
empty set, every top at the bottoms, and every top at the bottoms without each bottom where it
was positive, VERIFY asks only at reachable sets of the least gate: the candidate predecessors
of a top are bottoms; a cover zero for the bottom `y` asks at the bottoms without `y` with the
tops that were positive there; `quiet` asks at the bottoms with the tops. -/
private theorem certified_heightTwoVerify (elems B T : List α) (P : List (α × α))
    (pos : List (α × Finset α)) (hTB : ∀ x ∈ T, x ∉ B) (h1 : ∀ y ∈ B, (y, ∅) ∈ pos)
    (h2 : ∀ x ∈ T, (x, B.toFinset) ∈ pos)
    (h3 : ∀ p ∈ P, (p.1, B.toFinset.erase p.2) ∈ pos) :
    Certified o pos (heightTwoVerify elems (B ++ T) T
      (refusedBelow ((T ×ˢ B).filter fun p => decide (p ∉ P)))) := by
  set R := (T ×ˢ B).filter fun p => decide (p ∉ P) with hR
  set L := (B ++ T).toFinset with hL
  have hmemR : ∀ {x y : α}, (x, y) ∈ R → x ∈ T ∧ y ∈ B := fun h =>
    List.mem_product.mp (List.mem_filter.mp h).1
  have hsub : ∀ pos₂ : List (α × Finset α), (∀ e ∈ pos, e ∈ pos₂) →
      ∀ S ⊆ B.toFinset, Reachable (leastGate pos₂).Enabled S := fun pos₂ hp S hS =>
    reachable_leastGate_of_known Reachable.empty (Finset.empty_subset S) fun z hz _ =>
      ⟨∅, hp _ (h1 z (List.mem_toFinset.mp (hS hz))), subset_rfl⟩
  have hBL : B.toFinset ⊆ L := fun z hz =>
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hz))
  have hreachL : ∀ pos₂ : List (α × Finset α), (∀ e ∈ pos, e ∈ pos₂) →
      Reachable (leastGate pos₂).Enabled L := fun pos₂ hp =>
    reachable_leastGate_of_known (hsub pos₂ hp _ subset_rfl) hBL fun z hz hzB => by
      rcases List.mem_append.mp (List.mem_toFinset.mp hz) with hz | hz
      · exact absurd (List.mem_toFinset.mpr hz) hzB
      · exact ⟨B.toFinset, hp _ (h2 z hz), subset_rfl⟩
  have hreachC : ∀ pos₂ : List (α × Finset α), (∀ e ∈ pos, e ∈ pos₂) →
      ∀ p ∈ covers L (refusedBelow R),
        Reachable (leastGate pos₂).Enabled (L \ upSet L (refusedBelow R) p.1) := by
    intro pos₂ hp p hp₂
    obtain ⟨-, -, hyx, -⟩ := mem_covers.mp hp₂
    have hy : p.1 ∈ B := (hmemR hyx).2
    have hS₀ : B.toFinset.erase p.1 ⊆ L \ upSet L (refusedBelow R) p.1 := by
      intro z hz
      obtain ⟨hzy, hzB⟩ := Finset.mem_erase.mp hz
      refine Finset.mem_sdiff.mpr ⟨hBL hzB, fun hzu => ?_⟩
      rcases (mem_upSet.mp hzu).2 with h | h
      · exact hzy h
      · exact hTB z (hmemR h).1 (List.mem_toFinset.mp hzB)
    refine reachable_leastGate_of_known (hsub pos₂ hp _ (Finset.erase_subset _ _)) hS₀ ?_
    intro z hz hz₀
    obtain ⟨hzL, hzu⟩ := Finset.mem_sdiff.mp hz
    have hzy : z ≠ p.1 := fun h => hzu (mem_upSet.mpr ⟨hzL, .inl h⟩)
    have hzT : z ∈ T := by
      rcases List.mem_append.mp (List.mem_toFinset.mp hzL) with h | h
      · exact absurd (Finset.mem_erase.mpr ⟨hzy, List.mem_toFinset.mpr h⟩) hz₀
      · exact h
    have hzP : (z, p.1) ∈ P := by
      by_contra hn
      exact hzu (mem_upSet.mpr ⟨hzL, .inr (List.mem_filter.mpr
        ⟨List.mem_product.mpr ⟨hzT, hy⟩, decide_eq_true hn⟩)⟩)
    exact ⟨_, hp _ (h3 _ hzP), subset_rfl⟩
  rw [heightTwoVerify, certified_bind]
  refine ⟨certified_allOf o _ T pos fun x _ => ⟨hsub pos (fun _ h => h) _ fun y hy =>
    List.mem_toFinset.mpr (hmemR (mem_predSet.mp hy).2).2, trivial⟩, ?_⟩
  have hk1 := fun e (he : e ∈ pos) => mem_knownAfter o pos
    (Query.allOf (fun x => .ask x (predSet L (refusedBelow R) x) .done) T) he
  rw [certified_bind]
  refine ⟨certified_allOf o _ _ _ fun p hp =>
    ⟨hreachC _ hk1 p (mem_coverList.mp hp), trivial⟩, ?_⟩
  rw [certified_bind]
  exact ⟨certified_quiet o _ _ _ _ (hreachL _ fun e he => mem_knownAfter o _ _ (hk1 e he)),
    trivial⟩

end Certify

/-- **The branch is certified.** Against every oracle the branch asks only at sets that the
positive answers received so far show reachable: subsets of the bottoms; the bottoms without
`y` together with tops that were positive there; the bottoms with the tops. -/
theorem heightTwoBranch_certified (o : α → Finset α → Bool) (elems : List α) :
    Certified o [] (heightTwoBranch elems) := by
  rw [heightTwoBranch, certified_bind]
  refine ⟨certified_positives o _ _ elems [] fun _ _ => Reachable.empty, ?_⟩
  have hK1 : ∀ y ∈ (positives id (fun _ => (∅ : Finset α)) elems).run o,
      (y, ∅) ∈ knownAfter o [] (positives id (fun _ => ∅) elems) := by
    intro y hy
    rw [run_positives, List.mem_filter] at hy
    exact mem_knownAfter_positives o id (fun _ => ∅) elems [] hy.1 hy.2
  generalize (positives id (fun _ => (∅ : Finset α)) elems).run o = B at hK1 ⊢
  generalize knownAfter o [] (positives id (fun _ => ∅) elems) = K1 at hK1 ⊢
  have hBK : ∀ pos : List (α × Finset α), (∀ e ∈ K1, e ∈ pos) →
      ∀ S ⊆ B.toFinset, Reachable (leastGate pos).Enabled S := fun pos hp S hS =>
    reachable_leastGate_of_known Reachable.empty (Finset.empty_subset S) fun z hz _ =>
      ⟨∅, hp _ (hK1 z (List.mem_toFinset.mp (hS hz))), subset_rfl⟩
  rw [certified_bind]
  refine ⟨certified_positives o _ _ _ K1 fun _ _ => hBK K1 (fun _ h => h) _ subset_rfl, ?_⟩
  have hK2 : ∀ x ∈ (positives id (fun _ => B.toFinset)
      (elems.filter fun x => decide (x ∉ B))).run o, x ∉ B ∧ (x, B.toFinset) ∈
        knownAfter o K1 (positives id (fun _ => B.toFinset)
          (elems.filter fun x => decide (x ∉ B))) := by
    intro x hx
    rw [run_positives, List.mem_filter] at hx
    exact ⟨by simpa using (List.mem_filter.mp hx.1).2,
      mem_knownAfter_positives o id (fun _ => B.toFinset) _ K1 hx.1 hx.2⟩
  have hK12 : ∀ e ∈ K1, e ∈ knownAfter o K1 (positives id (fun _ => B.toFinset)
      (elems.filter fun x => decide (x ∉ B))) := fun e he => mem_knownAfter o K1 _ he
  generalize (positives id (fun _ => B.toFinset)
    (elems.filter fun x => decide (x ∉ B))).run o = T at hK2 ⊢
  generalize knownAfter o K1 (positives id (fun _ => B.toFinset)
    (elems.filter fun x => decide (x ∉ B))) = K2 at hK2 hK12 ⊢
  rw [certified_bind]
  refine ⟨certified_positives o _ _ _ K2 fun _ _ => hBK K2 hK12 _ (Finset.erase_subset _ _), ?_⟩
  have hK3 : ∀ p ∈ (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)).run o,
      (p.1, B.toFinset.erase p.2) ∈
        knownAfter o K2 (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)) := by
    intro p hp
    rw [run_positives, List.mem_filter] at hp
    exact mem_knownAfter_positives o Prod.fst (fun p => B.toFinset.erase p.2) _ K2 hp.1 hp.2
  have hK23 : ∀ e ∈ K2, e ∈
      knownAfter o K2 (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)) :=
    fun e he => mem_knownAfter o K2 _ he
  generalize (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)).run o = P at hK3 ⊢
  generalize knownAfter o K2 (positives Prod.fst (fun p => B.toFinset.erase p.2) (T ×ˢ B)) = K3
    at hK3 hK23 ⊢
  exact certified_heightTwoVerify o elems B T P K3 (fun x hx => (hK2 x hx).1)
    (fun y hy => hK23 _ (hK12 _ (hK1 y hy))) (fun x hx => hK23 _ (hK2 x hx).2) hK3

/-- The height-two recognizer is certified against every oracle. -/
theorem heightTwoRecognize_certified (o : α → Finset α → Bool) (elems : List α) :
    Certified o [] (heightTwoRecognize elems) :=
  acceptElse_certified o (heightTwoBranch_certified o elems) (certified_peelRecognize o elems)

end Program

/-! ## Soundness, acceptance and the count -/

section Correct

variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- **The branch is sound on every monotone gate.** When every check passes, the gate gives the
cover certificate of the candidate order, which is a strict order whatever the answers were,
so the family is the down-sets of that order. -/
theorem heightTwoBranch_sound {elems : List α} (hall : ∀ x, x ∈ elems) :
    SoundBranch (heightTwoBranch elems) := by
  intro G _ h
  rw [run_heightTwoBranch_eq, run_heightTwoVerify, run_quiet] at h
  obtain ⟨hpred, hcov, hdead⟩ := h
  refine interClosed_of_coverCert G ⟨fun x _ hxx => ?_, fun x _ y _ z _ hxy hyz => ?_⟩
    ⟨fun x hx => ?_, fun d hd => hdead d (hall d) (Finset.notMem_empty d) hd,
      fun p hp => of_decide_eq_false (hcov p hp)⟩
  · exact notMem_brB_of_mem_brT _ (mem_brR _ hxx).1 (mem_brR _ hxx).2
  · exact absurd (mem_brR _ hyz).2 (notMem_brB_of_mem_brT _ (mem_brR _ hxy).1)
  · rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hxB | hxT
    · exact G.mono x ∅ _ (Finset.empty_subset _) (of_decide_eq_true (List.mem_filter.mp hxB).2)
    · exact of_decide_eq_true (hpred x hxT)

variable (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]

section Run

variable {G} {elems : List α} (hall : ∀ x, x ∈ elems)
  (hi : InterClosed (family (monotone_locallyPersistent G))) (hG : HeightLE G 2)
include hall hi

/-- On a YES gate the branch finds the bottoms at the empty set. -/
private theorem mem_brB_iff (x : α) : x ∈ brB (oracle G) elems ↔ x ∈ bottoms G := by
  rw [brB, List.mem_filter, oracle, decide_eq_true_iff, enabled_empty_iff hi]
  exact and_iff_right (hall x)

/-- On a YES gate the bottoms of the branch are the bottoms of the order. -/
private theorem toFinset_brB : (brB (oracle G) elems).toFinset = bottoms G := by
  ext x
  rw [List.mem_toFinset, mem_brB_iff hall hi]

include hG

/-- On a YES gate of height at most two the branch finds the tops at the bottoms. -/
private theorem mem_brT_iff (x : α) : x ∈ brT (oracle G) elems ↔ x ∈ tops G := by
  rw [brT, List.mem_filter, List.mem_filter, toFinset_brB hall hi, decide_eq_true_iff,
    mem_brB_iff hall hi, oracle, decide_eq_true_iff, mem_tops, and_iff_right (hall x)]
  constructor
  · rintro ⟨hxB, h⟩
    exact ⟨(enabled_bottoms_iff hi hG hxB).mp h, hxB⟩
  · rintro ⟨hx, hxB⟩
    exact ⟨hxB, (enabled_bottoms_iff hi hG hxB).mpr hx⟩

/-- On a YES gate of height at most two the refused pairs are the pairs of the order. -/
private theorem mem_brR_iff (x y : α) :
    (x, y) ∈ brR (oracle G) elems ↔ x ∈ tops G ∧ y ∈ bottoms G ∧ strictNeeds G y x := by
  rw [brR, List.mem_filter, brP, decide_eq_true_iff, List.mem_filter, List.mem_product,
    mem_brT_iff hall hi hG, mem_brB_iff hall hi, toFinset_brB hall hi]
  constructor
  · rintro ⟨⟨hx, hy⟩, h⟩
    obtain ⟨hxL, hxB⟩ := (mem_tops G).mp hx
    refine ⟨hx, hy, ?_⟩
    by_contra hyx
    exact h ⟨⟨hx, hy⟩, decide_eq_true ((enabled_erase_iff hi hG hxL hxB hy).mpr hyx)⟩
  · rintro ⟨hx, hy, hyx⟩
    refine ⟨⟨hx, hy⟩, fun ⟨_, h⟩ => ?_⟩
    obtain ⟨hxL, hxB⟩ := (mem_tops G).mp hx
    exact (enabled_erase_iff hi hG hxL hxB hy).mp (of_decide_eq_true h) hyx

/-- On a YES gate of height at most two the word of the branch holds the live letters. -/
private theorem toFinset_brL :
    (brB (oracle G) elems ++ brT (oracle G) elems).toFinset = sat G ∅ := by
  ext x
  rw [List.mem_toFinset, List.mem_append, mem_brB_iff hall hi, mem_brT_iff hall hi hG,
    mem_tops]
  constructor
  · rintro (h | h)
    · exact bottoms_subset_sat G h
    · exact h.1
  · intro hx
    by_cases hxB : x ∈ bottoms G
    · exact .inl hxB
    · exact .inr ⟨hx, hxB⟩

/-- On a YES gate of height at most two the candidate order of the branch is the strict needs
relation on the live letters. -/
private theorem refusedBelow_brR_iff :
    ∀ e ∈ sat G ∅, ∀ d ∈ sat G ∅,
      refusedBelow (brR (oracle G) elems) e d ↔ e ≠ d ∧ e ∈ needs G d := by
  intro e he d hd
  show (d, e) ∈ brR (oracle G) elems ↔ strictNeeds G e d
  rw [mem_brR_iff hall hi hG]
  refine ⟨fun h => h.2.2, fun h => ⟨(mem_tops G).mpr ⟨hd, notMem_bottoms_of_strictNeeds G he h⟩,
    predSet_subset_bottoms G hG hd (mem_predSet.mpr ⟨he, h⟩), h⟩⟩

/-- On a YES gate of height at most two the gate gives the cover certificate of the candidate
order of the branch. -/
private theorem coverCert_branch :
    CoverCert (brB (oracle G) elems ++ brT (oracle G) elems).toFinset
      (refusedBelow (brR (oracle G) elems)) G := by
  have hlt := refusedBelow_brR_iff hall hi hG
  have hs : StrictOrderOn (brB (oracle G) elems ++ brT (oracle G) elems).toFinset
      (refusedBelow (brR (oracle G) elems)) := by
    rw [toFinset_brL hall hi hG]
    exact strictOrderOn_needs G hlt
  refine coverCert_of_reachable_iff G hs ?_
  rw [toFinset_brL hall hi hG]
  exact reachable_iff_isDown_needs G hi hlt

end Run

/-- **The branch accepts every YES gate of height at most two.** The bottoms and the tops are
found exactly, the refused pairs are exactly the pairs of the order, and the certificate of
the order holds. -/
theorem run_heightTwoBranch {elems : List α} (hall : ∀ x, x ∈ elems) (hG : YesHeightLE G 2) :
    (heightTwoBranch elems).run (oracle G) = true := by
  have hc := coverCert_branch hall hG.1 hG.2
  rw [run_heightTwoBranch_eq, run_heightTwoVerify, run_quiet]
  exact ⟨fun x hx => decide_eq_true (hc.1 x (List.mem_toFinset.mpr (List.mem_append_right _ hx))),
    fun p hp => decide_eq_false (hc.2.2 p hp), fun x _ _ hx => hc.2.1 x hx⟩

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

/-- **The exact count.** On a list of `n` distinct letters that holds every letter, against a
YES gate of height at most two with `b` bottoms, `t` tops and `c` covers, the branch asks
exactly `3 n - 2 b + b t + c` queries: `n` at the empty set, `n - b` at the bottoms, `b t` at
the bottoms without one, `t` at the predecessors, `c` cover zeros and `n - b - t` letters at
the live letters. -/
theorem cost_heightTwoBranch_eq {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup)
    (hG : YesHeightLE G 2) :
    (heightTwoBranch elems).cost (oracle G) =
      3 * elems.length - 2 * (bottoms G).card + (bottoms G).card * (tops G).card +
        (covers (sat G ∅) (strictNeeds G)).card := by
  obtain ⟨hi, h2⟩ := hG
  have hc := coverCert_branch hall hi h2
  have hBnd : (brB (oracle G) elems).Nodup := hnd.filter _
  have hTnd : (brT (oracle G) elems).Nodup := (hnd.filter _).filter _
  have hLnd : (brB (oracle G) elems ++ brT (oracle G) elems).Nodup :=
    List.nodup_append.mpr ⟨hBnd, hTnd, fun a ha b hb hab =>
      notMem_brB_of_mem_brT _ hb (hab ▸ ha)⟩
  have hb : (brB (oracle G) elems).length = (bottoms G).card := by
    rw [← List.toFinset_card_of_nodup hBnd, toFinset_brB hall hi]
  have ht : (brT (oracle G) elems).length = (tops G).card := by
    rw [← List.toFinset_card_of_nodup hTnd]
    congr 1
    ext x
    rw [List.mem_toFinset, mem_brT_iff hall hi h2]
  have hcov : (coverList (refusedBelow (brR (oracle G) elems))
      (brB (oracle G) elems ++ brT (oracle G) elems)).length =
        (covers (sat G ∅) (strictNeeds G)).card := by
    rw [length_coverList hLnd, toFinset_brL hall hi h2,
      covers_congr (refusedBelow_brR_iff hall hi h2)]
    rfl
  have hF := length_filter_notMem_add hall hnd hBnd
  have hQ := length_filter_notMem_add hall hnd hLnd
  have hquiet : (quiet ∅ (brB (oracle G) elems ++ brT (oracle G) elems).toFinset elems).cost
      (oracle G) = (elems.filter fun x =>
        decide (x ∉ brB (oracle G) elems ++ brT (oracle G) elems)).length := by
    rw [cost_quiet_eq _ _ _ _ fun x _ _ hx => decide_eq_false (hc.2.1 x hx)]
    congr 1
    refine List.filter_congr fun x _ => ?_
    simp
  rw [cost_heightTwoBranch_eq_sum, cost_heightTwoVerify, hcov, hquiet, List.length_product, hb,
    ht, Nat.mul_comm (tops G).card (bottoms G).card]
  rw [hb] at hF
  rw [List.length_append, hb, ht] at hQ
  generalize (bottoms G).card * (tops G).card = m
  omega

/-- Under height at most two every cover joins a bottom to a top, so there are at most `b t`
covers. -/
theorem card_covers_le_of_heightLE (hG : HeightLE G 2) :
    (covers (sat G ∅) (strictNeeds G)).card ≤ (bottoms G).card * (tops G).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hyL, hxL, hyx, -⟩ := mem_covers.mp hp
  exact Finset.mem_product.mpr ⟨predSet_subset_bottoms G hG hxL (mem_predSet.mpr ⟨hyL, hyx⟩),
    (mem_tops G).mpr ⟨hxL, notMem_bottoms_of_strictNeeds G hyL hyx⟩⟩

/-- The bottoms and the tops are live letters, so they number at most `card α`. -/
theorem card_bottoms_add_card_tops_le :
    (bottoms G).card + (tops G).card ≤ Fintype.card α := by
  rw [Nat.add_comm, tops, Finset.card_sdiff_add_card_eq_card (bottoms_subset_sat G)]
  exact Finset.card_le_univ _

end Correct

/-- **The arithmetic of the bound.** With `b + t ≤ n` and `c ≤ b t`,
`3 n - 2 b + b t + c ≤ 3 n + 2 ⌊(n - 1)² / 4⌋`: if `t ≥ 1`, then
`b t + c - 2 b ≤ 2 b (t - 1) ≤ 2 b (n - 1 - b) ≤ 2 ⌊(n - 1)² / 4⌋`. -/
theorem height_two_count_le {n b t c : ℕ} (hbt : b + t ≤ n) (hc : c ≤ b * t) :
    3 * n - 2 * b + b * t + c ≤ 3 * n + 2 * ((n - 1) ^ 2 / 4) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Nat.mul_zero] at hc ⊢
    omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hbs : b + s ≤ n - 1 := by omega
  have h4 : b * s * 4 ≤ (n - 1) ^ 2 := by
    have h1 : (b + s) * (b + s) ≤ (n - 1) * (n - 1) := Nat.mul_le_mul hbs hbs
    have h2 : 4 * (b * s) ≤ (b + s) * (b + s) := by
      zify
      nlinarith [sq_nonneg ((b : ℤ) - s)]
    rw [sq]
    omega
  have h5 : b * s ≤ (n - 1) ^ 2 / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr h4
  rw [Nat.mul_succ] at hc ⊢
  omega

section Recognizer

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **The height-two recognizer decides.** -/
theorem heightTwoRecognize_decides {elems : List α} (hall : ∀ x, x ∈ elems)
    (hnd : elems.Nodup) : Decides (heightTwoRecognize elems) :=
  acceptElse_decides (heightTwoBranch_sound hall) (peelRecognize_decides hall hnd)

/-- **The upper bound on YES gates of height at most two.** On a list of `n` distinct letters
that holds every letter, the recognizer asks at most `3 n + 2 ⌊(n - 1)² / 4⌋` queries against
every YES gate of height at most two. -/
theorem cost_heightTwoRecognize_le (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)]
    {elems : List α} (hall : ∀ x, x ∈ elems) (hnd : elems.Nodup) (hG : YesHeightLE G 2) :
    (heightTwoRecognize elems).cost (oracle G) ≤
      3 * elems.length + 2 * ((elems.length - 1) ^ 2 / 4) := by
  rw [heightTwoRecognize, cost_acceptElse_of_accept _ _ (run_heightTwoBranch G hall hG),
    cost_heightTwoBranch_eq G hall hnd hG]
  have hn : elems.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext x
    simp [hall x]
  rw [hn]
  exact height_two_count_le (card_bottoms_add_card_tops_le G) (card_covers_le_of_heightLE G hG.2)

end Recognizer

/-- **The upper bound on a finite alphabet.** On every finite alphabet of `n` letters some
algorithm decides every monotone gate and asks at most `3 n + 2 ⌊(n - 1)² / 4⌋` queries on
every YES gate of height at most two. -/
theorem exists_height_two_recognizer (α : Type*) [DecidableEq α] [Fintype α] :
    ∃ q : Query α Bool, Decides q ∧
      ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], YesHeightLE G 2 →
        q.cost (oracle G) ≤ 3 * Fintype.card α + 2 * ((Fintype.card α - 1) ^ 2 / 4) := by
  have hall : ∀ x : α, x ∈ (Finset.univ : Finset α).toList :=
    fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  refine ⟨heightTwoRecognize Finset.univ.toList,
    heightTwoRecognize_decides hall (Finset.nodup_toList _), fun G _ hG => ?_⟩
  have := cost_heightTwoRecognize_le G hall (Finset.nodup_toList _) hG
  rwa [Finset.length_toList, Finset.card_univ] at this

/-! ## The lower side: hybrid gates have height two -/

section Lower

variable {β τ : Type*} [DecidableEq β] [DecidableEq τ] [Fintype β] [Fintype τ]

/-- In a hybrid gate a letter of `β` strictly needs nothing: the set of that letter alone is
reachable. -/
private theorem not_strictNeeds_hybGate_inl (f : β → τ) (e : β ⊕ τ) (y : β) :
    ¬strictNeeds (hybGate f) e (.inl y) := by
  rintro ⟨hne, he⟩
  have hr : Reachable (hybGate f).Enabled {.inl y} :=
    (reachable_hybGate_iff f _).mpr fun x hx => absurd hx (by simp)
  exact hne (Finset.mem_singleton.mp
    ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_singleton_self _)))

/-- In a hybrid gate a strict predecessor is a letter of `β`: a letter of `τ` is reachable
together with all the letters of `β` alone. -/
private theorem exists_inl_of_strictNeeds_hybGate (f : β → τ) {e d : β ⊕ τ}
    (h : strictNeeds (hybGate f) e d) : ∃ y, e = .inl y := by
  cases d with
  | inl y => exact absurd h (not_strictNeeds_hybGate_inl f e y)
  | inr x =>
    obtain ⟨hne, he⟩ := h
    have hr : Reachable (hybGate f).Enabled (insert (.inr x) (Finset.univ.image Sum.inl)) :=
      (reachable_hybGate_iff f _).mpr fun _ _ y _ =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    rcases Finset.mem_insert.mp ((mem_needs_iff _ _ _).mp he _ hr (Finset.mem_insert_self _ _))
      with h | h
    · exact absurd h hne
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨y, rfl⟩

/-- The order of a hybrid gate has height at most two: a letter of `β` strictly needs nothing,
and a letter of `τ` strictly needs letters of `β` only. -/
theorem heightLE_hybGate (f : β → τ) : HeightLE (hybGate f) 2 := by
  rintro ⟨c, -, hc⟩
  obtain ⟨y, hy⟩ := exists_inl_of_strictNeeds_hybGate f (hc 1 2 (by decide))
  exact not_strictNeeds_hybGate_inl f (c 0) y (hy ▸ hc 0 1 (by decide))

/-- Every hybrid gate is a YES gate of height at most two. -/
theorem yesHeightLE_hybGate (f : β → τ) : YesHeightLE (hybGate f) 2 :=
  ⟨interClosed_hybGate f, heightLE_hybGate f⟩

/-- **The lower bound on YES gates of height at most two.** A deciding algorithm asks at least
`2 (card β) (card τ - 1)` queries against some hybrid gate, a YES gate of height at most
two. -/
theorem cost_ge_of_decides_height_two [Nonempty τ] {q : Query (β ⊕ τ) Bool} (hq : Decides q) :
    ∃ f : β → τ, YesHeightLE (hybGate f) 2 ∧
      2 * Fintype.card β * (Fintype.card τ - 1) ≤ q.cost (oracle (hybGate f)) := by
  obtain ⟨f, hf⟩ := cost_ge_of_decides_hybrid hq
  exact ⟨f, yesHeightLE_hybGate f, hf⟩

end Lower

/-- **The lower bound in closed form.** On `Fin (n / 2) ⊕ Fin (n - n / 2)`, an alphabet of `n`
letters, a deciding algorithm asks at least `2 ⌊(n - 1)² / 4⌋` queries against some YES gate
of height at most two. -/
theorem exists_yes_height_two_cost_ge (n : ℕ) {q : Query (Fin (n / 2) ⊕ Fin (n - n / 2)) Bool}
    (hq : Decides q) :
    ∃ (G : MonotoneGate (Fin (n / 2) ⊕ Fin (n - n / 2)))
      (_ : ∀ x s, Decidable (G.Enabled x s)),
      YesHeightLE G 2 ∧ 2 * ((n - 1) ^ 2 / 4) ≤ q.cost (oracle G) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let f : Fin (0 / 2) → Fin (0 - 0 / 2) := fun y => ⟨0, by have := y.isLt; omega⟩
    exact ⟨hybGate f, hybGate_decidable f, yesHeightLE_hybGate f, by norm_num⟩
  have : Nonempty (Fin (n - n / 2)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hY, hf⟩ := cost_ge_of_decides_height_two hq
  refine ⟨hybGate f, hybGate_decidable f, hY, ?_⟩
  rw [Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc, hybrid_bound] at hf
  exact hf

/-- **Acceptance of height-two YES gates, both sides.** On `Fin (n / 2) ⊕ Fin (n - n / 2)`, an
alphabet of `n` letters, some algorithm that decides every monotone gate asks at most
`3 n + 2 ⌊(n - 1)² / 4⌋` queries on every YES gate of height at most two, and every algorithm
that decides asks at least `2 ⌊(n - 1)² / 4⌋` on some such gate:
`2 ⌊(n - 1)² / 4⌋ ≤ A₂(n) ≤ 3 n + 2 ⌊(n - 1)² / 4⌋`. -/
theorem acceptance_height_two (n : ℕ) :
    (∃ q : Query (Fin (n / 2) ⊕ Fin (n - n / 2)) Bool, Decides q ∧
      ∀ (G : MonotoneGate (Fin (n / 2) ⊕ Fin (n - n / 2))) [∀ x s, Decidable (G.Enabled x s)],
        YesHeightLE G 2 → q.cost (oracle G) ≤ 3 * n + 2 * ((n - 1) ^ 2 / 4)) ∧
    ∀ q : Query (Fin (n / 2) ⊕ Fin (n - n / 2)) Bool, Decides q →
      ∃ (G : MonotoneGate (Fin (n / 2) ⊕ Fin (n - n / 2)))
        (_ : ∀ x s, Decidable (G.Enabled x s)),
        YesHeightLE G 2 ∧ 2 * ((n - 1) ^ 2 / 4) ≤ q.cost (oracle G) := by
  refine ⟨?_, fun q hq => exists_yes_height_two_cost_ge n hq⟩
  have h := exists_height_two_recognizer (Fin (n / 2) ⊕ Fin (n - n / 2))
  rw [card_alphabet_hybrid] at h
  exact h

end Minerva.Order.PosetRecognitionAcceptance

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.HeightLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.HeightLE

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.YesHeightLE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.YesHeightLE

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.bottoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.bottoms

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.tops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.tops

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.acceptElse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.acceptElse

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.cost_acceptElse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.cost_acceptElse

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.run_acceptElse_of_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.run_acceptElse_of_accept

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.cost_acceptElse_of_accept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.cost_acceptElse_of_accept

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.SoundBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.SoundBranch

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.soundBranch_of_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.soundBranch_of_decides

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.acceptElse_decides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.acceptElse_decides

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.acceptElse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.acceptElse_sound

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.acceptElse_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.acceptElse_certified

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.positives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.positives

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.coverZeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.coverZeros

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.refusedBelow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.refusedBelow

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.refusedBelow_decidable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.refusedBelow_decidable

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoVerify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoVerify

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch_certified

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize_certified

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoBranch_sound

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.run_heightTwoBranch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.run_heightTwoBranch

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.cost_heightTwoBranch_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.cost_heightTwoBranch_eq

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.card_covers_le_of_heightLE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.card_covers_le_of_heightLE

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.card_bottoms_add_card_tops_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.card_bottoms_add_card_tops_le

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.height_two_count_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.height_two_count_le

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize_decides' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightTwoRecognize_decides

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.cost_heightTwoRecognize_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.cost_heightTwoRecognize_le

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.exists_height_two_recognizer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.exists_height_two_recognizer

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.heightLE_hybGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.heightLE_hybGate

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.yesHeightLE_hybGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.yesHeightLE_hybGate

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.cost_ge_of_decides_height_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.cost_ge_of_decides_height_two

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.exists_yes_height_two_cost_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.exists_yes_height_two_cost_ge

/-- info: 'Minerva.Order.PosetRecognitionAcceptance.acceptance_height_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Order.PosetRecognitionAcceptance.acceptance_height_two
