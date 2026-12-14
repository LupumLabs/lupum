import Minerva.Process.Deadlock.PatternCheck
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Two-name lock programs: exact endpoints and potential cycles

THEOREM P2. A `WF`, `NoReacquire`, `Balanced` and `TwoNames` program over finitely many
threads has a reachable stuck state exactly when it has a potential cycle
(`stuck_reachable_iff_potentialCycle_twoNames`). `PatternCheck` decides it
(`stuck_reachable_iff_decide_twoNames`).

THEOREM E2. A tuple of prefixes with at most two names each is jointly reachable
exactly when its held sets are pairwise disjoint and its singleton-strength relation is
acyclic. The premises are `WF` and `NoReacquire` of the prefixes only
(`reaches_iff_strong_local`), or of the complete words (`reaches_iff_strong`).

## Setting

The step rule of `Locks`, Theorem AH vocabulary of `History` (`Reaches`, `HeldDisjoint`),
and `Pattern.Cycle`. `TwoNames P`: every script names at most two locks. `Strong u a b`:
the prefix of some thread ends holding exactly `{a}`, and its last operation releases
`b`. `StrongAcyclic u`: `Strong u` has no cycle.

## What the module owns

* The interface, off every class. `Descends P`: every potential cycle yields a potential
  cycle whose tuple is reachable. The forward half of PATTERN needs only `WF`,
  `NoReacquire` and `Balanced` (`potentialCycle_of_stuck`). With `Descends P` it is an
  equivalence (`stuck_reachable_iff_potentialCycle_of_descends`); a reachable stuck
  state gives `Descends P` (`descends_of_stuck`, through `reaches_restrict`). So for
  these programs PATTERN holds exactly when `Descends P` holds (`pattern_iff_descends`).
  `Descends` has two instances: `Nested` (`descends_of_nested`, by DESCENT) and two
  names (`descends_twoNames`).
* Episodes. `exists_lastEmpty` cuts a word at its last empty held set. Let the word name
  at most two locks. After that cut, an acquire outside the final held set occurs only
  in a strong prefix, and it acquires the released lock (`episode_outside`). The
  first-wait lemma (`firstWait`): a prefix that ends with a release and holds a lock
  has a strict prefix that holds one lock and waits at an acquire.
* E2. Sufficiency is `reaches_of_strongAcyclic`. First the neutral prefixes run one
  after another (`reaches_of_heldEmpty`). Then each final episode runs alone
  (`reaches_extend`, through `History.reach_solo`). The order is topological for the
  dependency "the episode of `t` acquires a lock that `j` holds at the end". A cycle of
  dependencies is a cycle of `Strong`. Necessity is `strongAcyclic_of_reaches`, with no
  premise on the program. Along a strong edge into a held lock, the acquire stamp
  strictly increases (`strong_stamp`).
* P2 (`descends_twoNames`). On a potential cycle each endpoint holds exactly the previous
  request (`Cycle.held_twoNames`), and every strong edge runs along the cycle
  (`Cycle.strong_tuple`). One weak endpoint removes one cycle edge, and E2 reaches the
  tuple (`Cycle.reaches_of_weak`, by the rank of `acyclic_of_arc`). If all endpoints
  are strong, each first wait has the same or the reversed orientation. One
  same-orientation replacement, or the replacement of all endpoints on the reversed
  cycle, gives a cycle with a weak endpoint. `Balanced` is not used for `Descends`.

## Premise witnesses

The pins are in `TwoNamesExamples`.

* The local form of E2 is strictly wider than the global form. `illTail_local` is a
  program that is not `WF`, with a `WF` prefix program at (2, 0).
* E2 sufficiency needs `WF` (`e2_needs_wf`), `NoReacquire` (`e2_needs_noReacquire`) and
  two names per prefix (`e2_needs_twoNames`, the 38-state pair at (5, 5)).
* `descends_twoNames` needs `WF` (`descends_needs_wf`) and `NoReacquire`
  (`descends_needs_noReacquire`).
* The forward half of P2 needs `WF` (`unowned_excluded`), `NoReacquire`
  (`reacquire_excluded`) and `Balanced`. The `Balanced` witness is `+A` beside `+A`
  (`PatternExamples.leak_excluded`); it is `WF` and `TwoNames` (`leak_twoNames_wf`).
* Both branches of `descends_twoNames` occur. `strongSame_descent` (same orientation)
  and `strongRev_descent` (reversed) each have a potential cycle at (3, 3) with an
  unreachable tuple, and a reachable one at (1, 1).
* `crossFree_inClass`: `+A +B -A -B` twice is in the class, not `Nested`, and deadlock
  free by P2.

## Excluded shapes

Each pin below is `WF`, `NoReacquire` and `Balanced`, not `TwoNames`, has a potential
cycle, and is deadlock free. The name counts and state counts are proved.

| Pin | Words | Names | States | Cycle at |
| --- | --- | --- | --- | --- |
| `fifo42_excluded` | `+G +A +B -G -A +A -B -A`, `+G +B +A -G -B +B -A -B` | 3, 3 | 42 | (5, 5) |
| `min36_excluded` | `+A +B -A +C -B -C`, `+A +B +C -B +B -A -B -C` | 3, 3 | 36 | (3, 4) |
| `once48_excluded` | `+A +B -A +C +D -B -C -D`, `+A +B -B +D +C -A -C -D` | 4, 4 | 48 | (4, 4) |

So PATTERN fails off the class. By P2, a false positive (a potential cycle and no
deadlock) among `WF`, `NoReacquire` and `Balanced` programs needs a word with at least
three names. `min36` is a pinned witness. It is the least false positive only in a finite
check (pairs of words over 3 locks, length at most 8); minimality is Q401.

## Non-claims

No complexity statement: the polynomial cycle test (`R:377-383`) stays paper, and the
decided verdict is the exponential enumeration of `PatternCheck`. No Rust and no claim
row. Laminar programs (EL, PL) are O80, not here. The mixed class (Q399) and FIFO
acquire-once (Q400) stay open. A potential cycle certifies some deadlock; it is not a
schedule to its endpoints (`strongSame_descent`, `strongRev_descent`). The 17-state
pair has no potential cycle at (3, 3): there the next operation of T0 is a release
(`pair17_no_cycle_at_33`). Its tuple at (3, 3) has disjoint held sets and is
unreachable, by a strong two-cycle. These are model theorems over the script semantics
of `Locks`; they make no claim about a Rust source program.

## Placement

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it. It shares the `Pattern` namespace
with `PatternCheck`, which it imports.

## Citations

The report: E2 (`R:331-349`), the first-wait lemma and P2 (`R:361-373`), the FIFO
pin (`R:441-456`). The intake, Audit 2, Audit 7 and "Next coherent slice: O79"
(register O79, Q399, Q400, Q401, P107). The statements are deductions over our
semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.Pattern

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History

variable {L Θ : Type*}

/-! ## Words: names, the last empty position, episodes -/

section Words

variable [DecidableEq L]

/-- The lock of an operation. -/
def opLock : Op L → L
  | .acquire l => l
  | .release l => l

/-- The locks that a word names. -/
def names (w : List (Op L)) : Finset L :=
  (w.map opLock).toFinset

/-- Every script names at most two locks. -/
def TwoNames (P : Θ → List (Op L)) : Prop :=
  ∀ i, (names (P i)).card ≤ 2

/-- Singleton strength: the prefix of some thread ends holding exactly `{a}`, and its
last operation releases `b`. -/
def Strong (u : Θ → List (Op L)) (a b : L) : Prop :=
  ∃ i, held (u i) = {a} ∧ (u i).getLast? = some (.release b)

/-- The singleton-strength relation has no cycle. -/
def StrongAcyclic (u : Θ → List (Op L)) : Prop :=
  ∀ a, ¬Relation.TransGen (Strong u) a a

instance [Fintype Θ] (P : Θ → List (Op L)) : Decidable (TwoNames P) :=
  inferInstanceAs (Decidable (∀ i, (names (P i)).card ≤ 2))

instance [Fintype Θ] (u : Θ → List (Op L)) (a b : L) : Decidable (Strong u a b) :=
  inferInstanceAs (Decidable (∃ i, held (u i) = {a} ∧ (u i).getLast? = some (.release b)))

theorem mem_names_of_mem {w : List (Op L)} {op : Op L} (h : op ∈ w) : opLock op ∈ names w := by
  simp only [names, List.mem_toFinset, List.mem_map]
  exact ⟨op, h, rfl⟩

theorem names_append (x y : List (Op L)) : names (x ++ y) = names x ∪ names y := by
  simp [names, List.toFinset_append]

theorem held_subset_names (w : List (Op L)) : held w ⊆ names w := fun a ha => by
  obtain ⟨x, y, rfl, -, -⟩ := mem_held_iff.mp ha
  exact mem_names_of_mem (op := .acquire a) (by simp)

theorem names_card_of_prefix {w x r : List (Op L)} (hw : w = x ++ r)
    (h : (names w).card ≤ 2) : (names x).card ≤ 2 := by
  refine le_trans (Finset.card_le_card ?_) h
  rw [hw, names_append]
  exact Finset.subset_union_left

/-- `WF` passes to prefixes. -/
theorem wf_prefix {P u : Θ → List (Op L)} (wf : WF P) (hpre : ∀ i, ∃ r, P i = u i ++ r) :
    WF u := fun i x l y h => by
  obtain ⟨r, hr⟩ := hpre i
  exact wf i x l (y ++ r) (by rw [hr, h]; simp)

/-- `NoReacquire` passes to prefixes. -/
theorem noReacquire_prefix {P u : Θ → List (Op L)} (hr : NoReacquire P)
    (hpre : ∀ i, ∃ r, P i = u i ++ r) : NoReacquire u := fun i x l y h => by
  obtain ⟨r, hr'⟩ := hpre i
  exact hr i x l (y ++ r) (by rw [hr', h]; simp)

/-- The last empty position: a split `w = n ++ e` with `held n = ∅`, after which no
nonempty prefix of `e` returns to the empty held set. -/
theorem exists_lastEmpty (w : List (Op L)) :
    ∃ n e, w = n ++ e ∧ held n = ∅ ∧ ∀ x, x <+: e → x ≠ [] → held (n ++ x) ≠ ∅ := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, rfl, fun x hx hne => absurd (List.prefix_nil.mp hx) hne⟩
  | append_singleton v op ih =>
    obtain ⟨n, e, rfl, hn, he⟩ := ih
    by_cases h : held (n ++ e ++ [op]) = ∅
    · exact ⟨n ++ e ++ [op], [], by simp, h, fun x hx hne => absurd (List.prefix_nil.mp hx) hne⟩
    · refine ⟨n, e ++ [op], by simp, hn, fun x hx hne => ?_⟩
      rcases List.prefix_concat_iff.mp hx with rfl | hx'
      · rwa [← List.append_assoc]
      · exact he x hx' hne

/-- An episode lemma. Let `n ++ e` name at most two locks, with `e` after the last empty
position. If `e` acquires a lock outside the final held set, then the prefix is strong:
the final held set is a singleton, and the last operation releases that lock. So a weak
singleton episode acquires no lock outside its final held set. -/
theorem episode_outside {n e : List (Op L)}
    (he : ∀ x, x <+: e → x ≠ [] → held (n ++ x) ≠ ∅)
    (hwf : ∀ x l y, n ++ e = x ++ .release l :: y → l ∈ held x) (hf : Fresh (n ++ e))
    (h2 : (names (n ++ e)).card ≤ 2) {l : L} (hl : .acquire l ∈ e)
    (hlH : l ∉ held (n ++ e)) :
    ∃ a, held (n ++ e) = {a} ∧ (n ++ e).getLast? = some (.release l) := by
  have hne : e ≠ [] := by
    rintro rfl
    simp at hl
  have hH : held (n ++ e) ≠ ∅ := he e (List.prefix_refl e) hne
  have hlN : l ∈ names (n ++ e) := by
    rw [names_append]
    exact Finset.mem_union_right _ (mem_names_of_mem (op := .acquire l) hl)
  obtain ⟨a, ha⟩ : ∃ a, held (n ++ e) = {a} := by
    rw [← Finset.card_eq_one]
    have hsub : held (n ++ e) ⊆ (names (n ++ e)).erase l := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hlH (h ▸ hx), held_subset_names _ hx⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hlN] at h1
    have h0 : 0 < (held (n ++ e)).card :=
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hH)
    omega
  refine ⟨a, ha, ?_⟩
  obtain ⟨e', op, rfl⟩ : ∃ e' op, e = e' ++ [op] := by
    rcases List.eq_nil_or_concat e with h | ⟨e', op, h⟩
    · exact absurd h hne
    · exact ⟨e', op, by simpa using h⟩
  have hsplit : n ++ (e' ++ [op]) = (n ++ e') ++ [op] := by simp
  have haH : a ∈ held (n ++ (e' ++ [op])) := by rw [ha]; exact Finset.mem_singleton_self a
  cases op with
  | acquire c =>
    exfalso
    have hc : c ∉ held (n ++ e') := hf (n ++ e') c [] (by simp)
    have ha' := ha
    rw [hsplit, held_append] at ha'
    change insert c (held (n ++ e')) = {a} at ha'
    have hca : c = a := by
      have : c ∈ ({a} : Finset L) := ha' ▸ Finset.mem_insert_self c _
      simpa using this
    have hemp : held (n ++ e') = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have : x ∈ ({a} : Finset L) := ha' ▸ Finset.mem_insert_of_mem hx
      rw [Finset.mem_singleton] at this
      subst this
      exact hc (hca ▸ hx)
    have he' : e' = [] := by
      by_contra h
      exact he e' (List.prefix_append e' [.acquire c]) h hemp
    subst he'
    simp only [List.nil_append, List.mem_singleton, Op.acquire.injEq] at hl
    subst hl
    exact hlH (hca ▸ haH)
  | release c =>
    have hcmem : c ∈ held (n ++ e') := hwf (n ++ e') c [] (by simp)
    have hcN : c ∈ names (n ++ (e' ++ [.release c])) :=
      mem_names_of_mem (op := .release c) (by simp)
    have hcH : c ∉ held (n ++ (e' ++ [.release c])) := by
      rw [hsplit, held_append]
      simp [record]
    have hca : c ≠ a := fun h => hcH (h ▸ haH)
    have hla : l ≠ a := fun h => hlH (h ▸ haH)
    have haN := held_subset_names _ haH
    have hcl : c = l := by
      by_contra hcl
      have hsub : ({a, l, c} : Finset L) ⊆ names (n ++ (e' ++ [.release c])) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact haN
        · exact hlN
        · exact hcN
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hla, Ne.symm hca]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hcl]), Finset.card_singleton] at hcard
      omega
    subst hcl
    rw [hsplit]
    simp

/-- The first-wait lemma. Let `p` hold a nonempty set and end with a release. Then `p`
has a strict prefix `q` that holds one lock `f` and ends with the acquire of `f`. In `w`,
an acquire of a lock `g` follows `q`. So `q` is a weak waiting endpoint. The proof takes
`q` one operation after the last empty position of `p`. -/
theorem firstWait {w p r : List (Op L)} (hw : w = p ++ r)
    (hwf : ∀ x l y, w = x ++ .release l :: y → l ∈ held x) (hp : held p ≠ ∅) {b : L}
    (hlast : p.getLast? = some (.release b)) :
    ∃ q f g z, w = q ++ .acquire g :: z ∧ held q = {f} ∧ q.getLast? = some (.acquire f) ∧
      q <+: p ∧ q.length < p.length := by
  obtain ⟨n, e, rfl, hn, he⟩ := exists_lastEmpty p
  cases e with
  | nil => simp [hn] at hp
  | cons op₁ e' =>
    cases op₁ with
    | release l =>
      exfalso
      have := hwf n l (e' ++ r) (by rw [hw]; simp)
      rw [hn] at this
      simp at this
    | acquire f =>
      have hq : held (n ++ [.acquire f]) = {f} := by
        rw [held_append, hn]
        simp [record]
      cases e' with
      | nil => simp at hlast
      | cons op₂ e'' =>
        cases op₂ with
        | release g =>
          exfalso
          have hg := hwf (n ++ [.acquire f]) g (e'' ++ r) (by rw [hw]; simp)
          rw [hq, Finset.mem_singleton] at hg
          subst hg
          refine he [.acquire g, .release g] ⟨e'', rfl⟩ (by simp) ?_
          rw [show n ++ [Op.acquire g, .release g] = (n ++ [.acquire g]) ++ [.release g] by simp,
            held_append, hq]
          simp [record]
        | acquire g =>
          exact ⟨n ++ [.acquire f], f, g, e'' ++ r, by rw [hw]; simp, hq, by simp,
            ⟨.acquire g :: e'', by simp⟩, by simp⟩

omit [DecidableEq L] in
/-- A relation whose edges run `b m → b (m + 1)` along an injective cyclic arc, never at
`m₀`, has no cycle. -/
theorem acyclic_of_arc {N : ℕ} (b : Fin (N + 2) → L) (hb : Function.Injective b)
    (m₀ : Fin (N + 2)) {R : L → L → Prop}
    (hR : ∀ x y, R x y → ∃ m, m ≠ m₀ ∧ x = b m ∧ y = b (m + 1)) :
    ∀ x, ¬Relation.TransGen R x x := by
  classical
  let ρ : Fin (N + 2) → ℕ := fun m => (m - m₀ - 1 : Fin (N + 2)).val
  have hstep : ∀ m, m ≠ m₀ → ρ m < ρ (m + 1) := by
    intro m hm
    have hd : m - m₀ ≠ 0 := sub_ne_zero.mpr hm
    have h1 : (m + 1 - m₀ - 1 : Fin (N + 2)) = m - m₀ := by abel
    have hv : (m - m₀).val ≠ 0 := fun h => hd (Fin.ext (by simpa using h))
    simp only [ρ, h1]
    rw [Fin.coe_sub_one, if_neg hd]
    omega
  let f : L → ℕ := fun x => if h : ∃ m, b m = x then ρ h.choose else 0
  have hf : ∀ m, f (b m) = ρ m := by
    intro m
    have h : ∃ m', b m' = b m := ⟨m, rfl⟩
    simp only [f, dif_pos h]
    rw [hb h.choose_spec]
  have key : ∀ {x y}, Relation.TransGen R x y → f x < f y := by
    intro x y hxy
    induction hxy with
    | single h =>
      obtain ⟨m, hm, rfl, rfl⟩ := hR _ _ h
      rw [hf, hf]
      exact hstep m hm
    | tail _ h ih =>
      obtain ⟨m, hm, rfl, rfl⟩ := hR _ _ h
      refine ih.trans ?_
      rw [hf, hf]
      exact hstep m hm
  exact fun x hx => lt_irrefl _ (key hx)

end Words

section Main

variable [DecidableEq L] [DecidableEq Θ]

/-! ## The interface: `Descends` -/

/-- Every potential cycle yields a potential cycle whose tuple is reachable. -/
def Descends (P : Θ → List (Op L)) : Prop :=
  ∀ _ : Cycle P, ∃ c' : Cycle P, Reaches P c'.tuple

/-- The executed prefixes of a family `T` of threads, with every other thread reset to its
start, are jointly reachable. No premise on the program: an acquire of a thread of `T`
finds its lock free, because only threads of `T` hold locks. -/
theorem reaches_restrict {P : Θ → List (Op L)} {s : State L Θ} (hs : system.Reach (root P) s)
    (T : Θ → Prop) [DecidablePred T] :
    ∀ {u : Θ → List (Op L)}, (∀ i, P i = u i ++ s.program i) →
      Reaches P fun i => if T i then u i else [] := by
  induction hs with
  | refl =>
    intro u hu
    have hnil : ∀ i, u i = [] := fun i => by
      have := congrArg List.length (hu i)
      simp only [root, List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    exact ⟨root P, .refl _ _, fun i => by simp [hnil i, root]⟩
  | @tail s₀ s hs₀ hm ih =>
    intro u hu
    obtain ⟨j, hj⟩ := hm
    choose u₀ hu₀ hH₀ using tracks_of_reach hs₀
    obtain ⟨s', hs', hv'⟩ := ih hu₀
    have hj' : fire s₀ j = some s := hj
    obtain ⟨op, hop, hprog⟩ : ∃ op, s₀.program j = op :: s.program j ∧
        ∀ i, i ≠ j → s.program i = s₀.program i := by
      rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
      · exact ⟨.acquire l, by simp [hk], fun i hi => by simp [hi]⟩
      · exact ⟨.release l, by simp [hk], fun i hi => by simp [hi]⟩
    have hui : ∀ i, i ≠ j → u i = u₀ i := fun i hi => by
      have := (hu i).symm.trans (hu₀ i)
      rw [hprog i hi] at this
      exact List.append_cancel_right this
    have huj : u j = u₀ j ++ [op] := by
      have := (hu j).symm.trans (hu₀ j)
      rw [hop] at this
      exact List.append_cancel_right (this.trans (by simp))
    by_cases hT : T j
    · have hsj : s'.program j = [op] ++ s.program j := by
        have := (hv' j).symm.trans (hu₀ j)
        dsimp only at this
        rw [if_pos hT, hop] at this
        exact List.append_cancel_left this
      have hsub : ∀ i l, l ∈ held (if T i then u₀ i else []) → s₀.holder l = some i := by
        intro i l hl
        split_ifs at hl
        · exact (hH₀ i l).mpr hl
        · simp [held] at hl
      obtain ⟨t, ht, htp⟩ := reach_solo (busy := fun l => ∃ i, s₀.holder l = some i) (i := j)
        [op] s' (held (u₀ j)) (s.program j)
        (fun l => by rw [holder_of_reach hs' hv' j l, if_pos hT])
        (fun l i _ h => ⟨i, hsub i l ((holder_of_reach hs' hv' i l).mp h)⟩) hsj
        (fun x l y hw => by
          obtain ⟨rfl, hop', rfl⟩ : x = [] ∧ op = .acquire l ∧ y = [] := by
            cases x with
            | nil => simpa using hw
            | cons a x => simp at hw
          have hfree : s₀.holder l = none := by
            rcases fire_eq_some_iff.mp hj' with ⟨l', rest, hk, hf, -⟩ | ⟨l', rest, hk, -, -⟩
            · rw [hop, hop'] at hk
              cases hk
              exact hf
            · rw [hop, hop'] at hk
              cases hk
          refine ⟨fun h => ?_, fun ⟨i, hi⟩ => by rw [hfree] at hi; cases hi⟩
          rw [List.foldl_nil, ← hH₀ j l, hfree] at h
          cases h)
        (fun x l y hw => by
          obtain ⟨rfl, hop', rfl⟩ : x = [] ∧ op = .release l ∧ y = [] := by
            cases x with
            | nil => simpa using hw
            | cons a x => simp at hw
          rcases fire_eq_some_iff.mp hj' with ⟨l', rest, hk, -, -⟩ | ⟨l', rest, hk, hh, -⟩
          · rw [hop, hop'] at hk
            cases hk
          · rw [hop, hop'] at hk
            cases hk
            exact (hH₀ j l).mp hh)
      refine ⟨t, hs'.trans ht, fun i => ?_⟩
      dsimp only
      rw [htp]
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self, if_pos hT, huj, hu₀ i, hop]
        simp
      · rw [Function.update_of_ne hij, hui i hij]
        exact hv' i
    · refine ⟨s', hs', fun i => ?_⟩
      dsimp only
      by_cases hij : i = j
      · subst hij
        rw [if_neg hT]
        simpa [if_neg hT] using hv' i
      · rw [hui i hij]
        exact hv' i

/-- The forward half of PATTERN off every class: a reachable stuck state of a `WF`,
`NoReacquire` and `Balanced` program gives a potential cycle. -/
theorem potentialCycle_of_stuck [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (bal : Balanced P)
    (h : system.closure (Stuck system Final) (root P)) : PotentialCycle P := by
  obtain ⟨s, hs, hstuck⟩ := h
  have hc := stuck_waitCycle wf bal hs hstuck
  choose u hu _ using tracks_of_reach hs
  obtain ⟨c, -⟩ := cycle_of_waitCycle hr hs hu hc
  exact ⟨c⟩

/-- A reachable stuck state of a `WF`, `NoReacquire` and `Balanced` program gives
`Descends`: the cycle at its executed prefixes has a reachable tuple. -/
theorem descends_of_stuck [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (bal : Balanced P)
    (h : system.closure (Stuck system Final) (root P)) : Descends P := by
  classical
  obtain ⟨s, hs, hstuck⟩ := h
  have hc := stuck_waitCycle wf bal hs hstuck
  choose u hu _ using tracks_of_reach hs
  obtain ⟨c, hc'⟩ := cycle_of_waitCycle hr hs hu hc
  intro _
  refine ⟨c, ?_⟩
  have key := reaches_restrict hs (fun i => ∃ k, c.thread k = i) hu
  have heq : c.tuple = fun i => if ∃ k, c.thread k = i then u i else [] := by
    funext i
    split_ifs with hi
    · obtain ⟨k, rfl⟩ := hi
      rcases hc' (c.thread k) with h0 | h0
      · exfalso
        have hm := c.next (k - 1)
        rw [show k - 1 + 1 = k by abel, ← c.tuple_thread, h0] at hm
        simp [held] at hm
      · exact h0
    · push Not at hi
      exact c.tuple_other hi
  rwa [heq]

/-- PATTERN from `Descends`: for `WF`, `NoReacquire` and `Balanced` programs over finitely
many threads with `Descends`, a stuck state is reachable exactly when a potential cycle
exists. -/
theorem stuck_reachable_iff_potentialCycle_of_descends [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF P) (hr : NoReacquire P) (bal : Balanced P) (hd : Descends P) :
    system.closure (Stuck system Final) (root P) ↔ PotentialCycle P := by
  refine ⟨potentialCycle_of_stuck wf hr bal, fun ⟨c⟩ => ?_⟩
  obtain ⟨c', hc'⟩ := hd c
  obtain ⟨s, hs, hwc⟩ := waitCycle_of_reaches c' hc'
  obtain ⟨t, ht, hstuck⟩ := hwc.closure_stuck
  exact ⟨t, hs.trans ht, hstuck⟩

/-- `Descends` is exact: for `WF`, `NoReacquire` and `Balanced` programs, PATTERN holds
exactly when `Descends` holds. -/
theorem pattern_iff_descends [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (bal : Balanced P) :
    (system.closure (Stuck system Final) (root P) ↔ PotentialCycle P) ↔ Descends P :=
  ⟨fun h c => descends_of_stuck wf hr bal (h.mpr ⟨c⟩) c,
    stuck_reachable_iff_potentialCycle_of_descends wf hr bal⟩

/-- `Descends` holds for `Nested` and `NoReacquire` programs, by DESCENT
(`Pattern.descent_cycle`). -/
theorem descends_of_nested [Fintype Θ] {P : Θ → List (Op L)} (hn : Nested P)
    (hr : NoReacquire P) : Descends P := by
  intro c
  by_cases h : Reaches P c.tuple
  · exact ⟨c, h⟩
  · obtain ⟨c', hc', -⟩ := descent_cycle hn hr c h
    exact ⟨c', hc'⟩

/-! ## E2: exact endpoints of two-name prefixes -/

/-- One thread runs a word from a reachable tuple. Each acquire of the word takes a lock
that no other thread holds at its endpoint. `WF` and `NoReacquire` are asked of the
extended prefix only. -/
theorem reaches_extend {P : Θ → List (Op L)} {v : Θ → List (Op L)} (hv : Reaches P v)
    {t : Θ} {w r : List (Op L)} (hP : P t = v t ++ w ++ r)
    (hwf : ∀ x l y, v t ++ w = x ++ .release l :: y → l ∈ held x) (hfr : Fresh (v t ++ w))
    (hfree : ∀ x l y j, w = x ++ .acquire l :: y → j ≠ t → l ∉ held (v j)) :
    Reaches P (Function.update v t (v t ++ w)) := by
  obtain ⟨s, hs, hu⟩ := hv
  have hst : s.program t = w ++ r := by
    have := (hu t).symm.trans hP
    rw [List.append_assoc] at this
    exact List.append_cancel_left this
  obtain ⟨s', hs', hp'⟩ := reach_solo (busy := fun l => ∃ j, j ≠ t ∧ l ∈ held (v j)) (i := t)
    w s (held (v t)) r (holder_of_reach hs hu t)
    (fun l j hj h => ⟨j, hj, (holder_of_reach hs hu j l).mp h⟩) hst
    (fun x l y hw => ⟨by
        have := hfr (v t ++ x) l y (by rw [hw]; simp)
        rwa [held, List.foldl_append] at this,
      fun ⟨j, hj, hl⟩ => hfree x l y j hw hj hl⟩)
    (fun x l y hw => by
      have := hwf (v t ++ x) l y (by rw [hw]; simp)
      rwa [held, List.foldl_append] at this)
  refine ⟨s', hs.trans hs', fun i => ?_⟩
  rw [hp']
  by_cases hi : i = t
  · subst hi
    simp [hP]
  · simp [Function.update_of_ne hi, hu i]

/-- Prefixes with empty held sets run one after another. `WF` and `NoReacquire` are asked
of the prefixes only. -/
theorem reaches_of_heldEmpty [Fintype Θ] {P v : Θ → List (Op L)} (wf : WF v)
    (hr : NoReacquire v) (hpre : ∀ i, ∃ r, P i = v i ++ r) (hemp : ∀ i, held (v i) = ∅) :
    Reaches P v := by
  have key : ∀ S : Finset Θ, Reaches P fun i => if i ∈ S then v i else [] := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨root P, .refl _ _, fun i => by simp [root]⟩
    | @insert t S ht ih =>
      obtain ⟨r, hr'⟩ := hpre t
      have hext := reaches_extend ih (t := t) (w := v t) (r := r) (by simp [ht, hr'])
        (by simpa [ht] using wf t) (by
          show Fresh ((if t ∈ S then v t else []) ++ v t)
          rw [if_neg ht, List.nil_append]
          exact hr t)
        (fun x l y j _ _ => by
          split_ifs
          · rw [hemp j]
            exact Finset.notMem_empty l
          · simp [held])
      convert hext using 1
      funext i
      by_cases hi : i = t
      · subst hi
        simp [ht]
      · simp [Finset.mem_insert, hi]
  simpa using key Finset.univ

/-- Sufficiency of E2, local to the prefixes. `WF` and `NoReacquire` prefixes with at
most two names, pairwise disjoint held sets and an acyclic singleton-strength relation
are jointly reachable. The neutral prefixes run first, one after another. Then the
final episodes run alone. A thread runs before every thread whose final held set its
episode acquires from. -/
theorem reaches_of_strongAcyclic [Fintype Θ] {P u : Θ → List (Op L)} (wf : WF u)
    (hr : NoReacquire u) (hpre : ∀ i, ∃ r, P i = u i ++ r) (h2 : ∀ i, (names (u i)).card ≤ 2)
    (hdisj : HeldDisjoint u) (hacyc : StrongAcyclic u) : Reaches P u := by
  classical
  choose n e hne hn he using fun i => exists_lastEmpty (u i)
  choose r hr' using hpre
  have hwf : ∀ i x l y, u i = x ++ .release l :: y → l ∈ held x := wf
  have hfr : ∀ i, Fresh (u i) := hr
  -- `Dep t j`: the episode of `t` acquires a lock of the final held set of `j`.
  let Dep : Θ → Θ → Prop := fun t j => t ≠ j ∧ ∃ l, .acquire l ∈ e t ∧ l ∈ held (u j)
  have hdep : ∀ {t j}, Dep t j → ∃ a b, held (u t) = {a} ∧ Strong u a b ∧ b ∈ held (u j) := by
    rintro t j ⟨htj, l, hl, hlj⟩
    have hlt : l ∉ held (u t) := fun h => Finset.disjoint_left.mp (hdisj t j htj) h hlj
    rw [hne t] at hlt
    obtain ⟨a, ha, hlast⟩ := episode_outside (he t) (by rw [← hne t]; exact hwf t)
      (by rw [← hne t]; exact hfr t) (by rw [← hne t]; exact h2 t) hl hlt
    rw [← hne t] at ha hlast
    exact ⟨a, l, ha, ⟨t, ha, hlast⟩, hlj⟩
  have hchain : ∀ {x y}, Relation.TransGen Dep x y → ∀ a c, held (u x) = {a} →
      held (u y) = {c} → Relation.TransGen (Strong u) a c := by
    intro x y hxy
    induction hxy with
    | single h =>
      intro a c ha hc
      obtain ⟨a', b, ha', hs, hb⟩ := hdep h
      obtain rfl : a = a' := Finset.singleton_inj.mp (ha.symm.trans ha')
      rw [hc, Finset.mem_singleton] at hb
      subst hb
      exact .single hs
    | tail _ h ih =>
      intro a c ha hc
      obtain ⟨d, b, hd, hs, hb⟩ := hdep h
      rw [hc, Finset.mem_singleton] at hb
      subst hb
      exact .tail (ih a d ha hd) hs
  have hDacyc : ∀ x, ¬Relation.TransGen Dep x x := by
    intro x hx
    obtain ⟨y, hxy, -⟩ := Relation.TransGen.head'_iff.mp hx
    obtain ⟨a, -, ha, -, -⟩ := hdep hxy
    exact hacyc a (hchain hx a a ha ha)
  -- The episodes of the threads in `U` are still to run.
  have phase : ∀ k (U : Finset Θ), U.card = k → (∀ j, j ∉ U → ∀ t ∈ U, ¬Dep t j) →
      Reaches P (fun i => if i ∈ U then n i else u i) → Reaches P u := by
    intro k
    induction k with
    | zero =>
      intro U hU _ h
      rw [Finset.card_eq_zero] at hU
      subst hU
      simpa using h
    | succ k ih =>
      intro U hU hinv h
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t, htU, hsink⟩ := exists_sink (R := Function.swap Dep) U hUne
        (fun a ha => hDacyc a (Relation.transGen_swap.mp ha))
      have hinv' : ∀ j, j ∉ U.erase t → ∀ t' ∈ U.erase t, ¬Dep t' j := by
        intro j hj t' ht'
        by_cases hjt : j = t
        · subst hjt
          exact hsink t' (Finset.mem_of_mem_erase ht')
        · exact hinv j (fun h => hj (Finset.mem_erase.mpr ⟨hjt, h⟩)) t'
            (Finset.mem_of_mem_erase ht')
      refine ih (U.erase t) (by rw [Finset.card_erase_of_mem htU, hU]; rfl) hinv' ?_
      have hext := reaches_extend h (t := t) (w := e t) (r := r t)
        (by simp [htU, hr' t, hne t]) (by simpa [htU, ← hne t] using wf t)
        (by simpa [htU, ← hne t] using hfr t)
        (fun x l y j hw hjt => by
          split_ifs with hjU
          · rw [hn j]
            exact Finset.notMem_empty l
          · intro hl
            exact hinv j hjU t htU ⟨Ne.symm hjt, l, by rw [hw]; simp, hl⟩)
      convert hext using 1
      funext i
      by_cases hi : i = t
      · subst hi
        simp [htU, hne]
      · simp [Finset.mem_erase, hi]
  refine phase _ Finset.univ rfl (fun j hj => absurd (Finset.mem_univ j) hj) ?_
  have hn' : (fun i => if i ∈ (Finset.univ : Finset Θ) then n i else u i) = n := by
    funext i
    simp
  rw [hn']
  have hnu : ∀ i, ∃ r, u i = n i ++ r := fun i => ⟨e i, hne i⟩
  exact reaches_of_heldEmpty (wf_prefix wf hnu) (noReacquire_prefix hr hnu)
    (fun i => ⟨e i ++ r i, by rw [hr' i, hne i, List.append_assoc]⟩) hn

/-- Along a path from the root, stamp each held lock with the time of its acquire. Along
a singleton-strength edge into a held lock the stamp strictly increases. No premise on
the program. -/
theorem strong_stamp {P : Θ → List (Op L)} {s : State L Θ} (hs : system.Reach (root P) s) :
    ∀ {u : Θ → List (Op L)}, (∀ i, P i = u i ++ s.program i) →
      ∃ (N : ℕ) (τ : L → ℕ), (∀ i l, l ∈ held (u i) → τ l < N) ∧
        ∀ a b, Strong u a b → ∀ j, b ∈ held (u j) → τ a < τ b := by
  induction hs with
  | refl =>
    intro u hu
    have hnil : ∀ i, u i = [] := fun i => by
      have := congrArg List.length (hu i)
      simp only [root, List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    refine ⟨0, fun _ => 0, fun i l hl => by simp [hnil i, held] at hl,
      fun a b ⟨i, hi, _⟩ => ?_⟩
    rw [hnil i] at hi
    exact absurd hi.symm (Finset.singleton_ne_empty a)
  | @tail s₀ s hs₀ hm ih =>
    intro u hu
    obtain ⟨j, hj⟩ := hm
    choose u₀ hu₀ hH₀ using tracks_of_reach hs₀
    obtain ⟨N, τ, hN, hτ⟩ := ih hu₀
    have hj' : fire s₀ j = some s := hj
    obtain ⟨op, hop, hprog⟩ : ∃ op, s₀.program j = op :: s.program j ∧
        ∀ i, i ≠ j → s.program i = s₀.program i := by
      rcases fire_eq_some_iff.mp hj' with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
      · exact ⟨.acquire l, by simp [hk], fun i hi => by simp [hi]⟩
      · exact ⟨.release l, by simp [hk], fun i hi => by simp [hi]⟩
    have hui : ∀ i, i ≠ j → u i = u₀ i := fun i hi => by
      have := (hu i).symm.trans (hu₀ i)
      rw [hprog i hi] at this
      exact List.append_cancel_right this
    have huj : u j = u₀ j ++ [op] := by
      have := (hu j).symm.trans (hu₀ j)
      rw [hop] at this
      exact List.append_cancel_right (this.trans (by simp))
    cases op with
    | acquire l =>
      have hfree : s₀.holder l = none := by
        rcases fire_eq_some_iff.mp hj' with ⟨l', rest, hk, hf, -⟩ | ⟨l', rest, hk, -, -⟩
        · rw [hop] at hk
          cases hk
          exact hf
        · rw [hop] at hk
          cases hk
      have hnot : ∀ i, l ∉ held (u₀ i) := fun i hl => by
        rw [← hH₀ i l, hfree] at hl
        cases hl
      have hheld : ∀ i m, m ∈ held (u i) → m = l ∨ m ∈ held (u₀ i) := by
        intro i m hm
        by_cases hij : i = j
        · subst hij
          rw [huj, held_append] at hm
          exact Finset.mem_insert.mp hm
        · rw [hui i hij] at hm
          exact Or.inr hm
      refine ⟨N + 1, Function.update τ l N, fun i m hm => ?_, fun a b ⟨i, hi, hlast⟩ k hb => ?_⟩
      · rcases hheld i m hm with rfl | hm'
        · simp
        · have hml : m ≠ l := fun h => hnot i (h ▸ hm')
          rw [Function.update_of_ne hml]
          exact (hN i m hm').trans (Nat.lt_succ_self N)
      · have hij : i ≠ j := by
          rintro rfl
          rw [huj] at hlast
          simp at hlast
        rw [hui i hij] at hi hlast
        have ha : a ∈ held (u₀ i) := by
          rw [hi]
          exact Finset.mem_singleton_self a
        have hal : a ≠ l := fun h => hnot i (h ▸ ha)
        rw [Function.update_of_ne hal]
        rcases hheld k b hb with rfl | hb'
        · rw [Function.update_self]
          exact hN i a ha
        · have hbl : b ≠ l := fun h => hnot k (h ▸ hb')
          rw [Function.update_of_ne hbl]
          exact hτ a b ⟨i, hi, hlast⟩ k hb'
    | release l =>
      have hheld' : s₀.holder l = some j := by
        rcases fire_eq_some_iff.mp hj' with ⟨l', rest, hk, -, -⟩ | ⟨l', rest, hk, hh, -⟩
        · rw [hop] at hk
          cases hk
        · rw [hop] at hk
          cases hk
          exact hh
      have hlj : l ∈ held (u₀ j) := (hH₀ j l).mp hheld'
      have hdisj0 := heldDisjoint_of_reaches ⟨s₀, hs₀, hu₀⟩
      have hsub : ∀ i m, m ∈ held (u i) → m ∈ held (u₀ i) ∧ m ≠ l := by
        intro i m hm
        by_cases hij : i = j
        · subst hij
          rw [huj, held_append] at hm
          exact (Finset.mem_erase.mp hm).symm
        · rw [hui i hij] at hm
          exact ⟨hm, fun h => Finset.disjoint_left.mp (hdisj0 i j hij) hm (h ▸ hlj)⟩
      refine ⟨N, τ, fun i m hm => hN i m (hsub i m hm).1, fun a b ⟨i, hi, hlast⟩ k hb => ?_⟩
      by_cases hij : i = j
      · subst hij
        rw [huj] at hlast
        simp at hlast
        subst hlast
        exact absurd rfl (hsub k _ hb).2
      · rw [hui i hij] at hi hlast
        exact hτ a b ⟨i, hi, hlast⟩ k (hsub k b hb).1

/-- Necessity of E2: a reachable tuple has an acyclic singleton-strength relation. Along
a strong cycle the final acquire times would strictly increase. No premise on the
program. -/
theorem strongAcyclic_of_reaches {P u : Θ → List (Op L)} (h : Reaches P u) :
    StrongAcyclic u := by
  obtain ⟨s, hs, hu⟩ := h
  obtain ⟨N, τ, -, hτ⟩ := strong_stamp hs hu
  have hsrc : ∀ {a b}, Strong u a b → ∃ i, a ∈ held (u i) := fun ⟨i, hi, _⟩ =>
    ⟨i, by rw [hi]; exact Finset.mem_singleton_self _⟩
  have key : ∀ {a b}, Relation.TransGen (Strong u) a b → (∃ j, b ∈ held (u j)) → τ a < τ b := by
    intro a b hab
    induction hab using Relation.TransGen.head_induction_on with
    | single h => exact fun ⟨j, hj⟩ => hτ _ _ h j hj
    | head h hcb ih =>
      intro hb
      obtain ⟨d, hcd, -⟩ := Relation.TransGen.head'_iff.mp hcb
      obtain ⟨j, hj⟩ := hsrc hcd
      exact (hτ _ _ h j hj).trans (ih hb)
  intro a ha
  obtain ⟨b, hab, -⟩ := Relation.TransGen.head'_iff.mp ha
  exact lt_irrefl _ (key ha (hsrc hab))

/-- THEOREM E2, local form. A tuple of `WF` and `NoReacquire` prefixes (the prefix
program `u`) with at most two names each is jointly reachable exactly when its held sets
are pairwise disjoint and its singleton-strength relation is acyclic. No premise on the
suffixes. -/
theorem reaches_iff_strong_local [Fintype Θ] {P u : Θ → List (Op L)} (wf : WF u)
    (hr : NoReacquire u) (hpre : ∀ i, ∃ r, P i = u i ++ r)
    (h2 : ∀ i, (names (u i)).card ≤ 2) :
    Reaches P u ↔ HeldDisjoint u ∧ StrongAcyclic u :=
  ⟨fun h => ⟨heldDisjoint_of_reaches h, strongAcyclic_of_reaches h⟩,
    fun h => reaches_of_strongAcyclic wf hr hpre h2 h.1 h.2⟩

/-- THEOREM E2. For `WF` and `NoReacquire` programs, a tuple of prefixes with at most two
names each is jointly reachable exactly when its held sets are pairwise disjoint and
its singleton-strength relation is acyclic. -/
theorem reaches_iff_strong [Fintype Θ] {P u : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (hpre : ∀ i, ∃ r, P i = u i ++ r)
    (h2 : ∀ i, (names (u i)).card ≤ 2) :
    Reaches P u ↔ HeldDisjoint u ∧ StrongAcyclic u :=
  reaches_iff_strong_local (wf_prefix wf hpre) (noReacquire_prefix hr hpre) hpre h2

/-- E2 at positions, for `TwoNames` programs. -/
theorem jointlyReachable_iff_strong [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (h2 : TwoNames P) (k : Θ → ℕ) :
    JointlyReachable P k ↔
      HeldDisjoint (fun i => (P i).take (k i)) ∧ StrongAcyclic (fun i => (P i).take (k i)) :=
  reaches_iff_strong wf hr (fun i => ⟨(P i).drop (k i), (List.take_append_drop _ _).symm⟩)
    fun i => names_card_of_prefix (List.take_append_drop (k i) (P i)).symm (h2 i)

/-! ## P2: potential cycles of two-name programs -/

omit [DecidableEq Θ] in
/-- On a potential cycle of a `TwoNames` program, each endpoint holds
exactly the lock that the previous thread requests, and its script names exactly that
lock and its own request. -/
theorem Cycle.held_twoNames {P : Θ → List (Op L)} (h2 : TwoNames P)
    (c : Cycle P) (k : Fin (c.len + 2)) :
    held (c.pre k) = {c.req (k - 1)} ∧ names (P (c.thread k)) = {c.req (k - 1), c.req k} ∧
      c.req (k - 1) ≠ c.req k := by
  obtain ⟨z, hz⟩ := c.wait k
  have hprev : c.req (k - 1) ∈ held (c.pre k) := by
    have := c.next (k - 1)
    rwa [show k - 1 + 1 = k by abel] at this
  have hkk : k ≠ k + 1 := fun h => by
    have := congrArg (fun x => (x - k).val) h
    simp at this
  have hnot : c.req k ∉ held (c.pre k) := fun h =>
    Finset.disjoint_left.mp (c.disjoint k (k + 1) hkk) h (c.next k)
  have hsubN : held (c.pre k) ⊆ names (P (c.thread k)) := by
    rw [hz, names_append]
    exact (held_subset_names _).trans Finset.subset_union_left
  have hreqN : c.req k ∈ names (P (c.thread k)) := by
    rw [hz]
    exact mem_names_of_mem (op := .acquire (c.req k)) (by simp)
  have hne : c.req (k - 1) ≠ c.req k := fun h => hnot (h ▸ hprev)
  have hN : names (P (c.thread k)) = {c.req (k - 1), c.req k} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hsubN hprev
      · exact hreqN
    · rw [Finset.card_pair hne]
      exact h2 _
  refine ⟨Finset.eq_singleton_iff_unique_mem.mpr ⟨hprev, fun x hx => ?_⟩, hN, hne⟩
  have hxN := hsubN hx
  rw [hN, Finset.mem_insert, Finset.mem_singleton] at hxN
  rcases hxN with h | h
  · exact h
  · exact absurd (h ▸ hx) hnot

omit [DecidableEq Θ] in
/-- The requests of a potential cycle are pairwise distinct. -/
theorem Cycle.req_injective {P : Θ → List (Op L)} (c : Cycle P) : Function.Injective c.req := by
  intro k k' h
  by_contra hkk
  have hne : k + 1 ≠ k' + 1 := fun e => hkk (add_right_cancel e)
  exact Finset.disjoint_left.mp (c.disjoint _ _ hne) (c.next k) (by rw [h]; exact c.next k')

/-- A singleton-strength edge of the tuple of a potential cycle of a `TwoNames` program
runs from the lock that an endpoint holds to its own request, and
that endpoint is strong. -/
theorem Cycle.strong_tuple {P : Θ → List (Op L)} (h2 : TwoNames P)
    (c : Cycle P) {x y : L} (h : Strong c.tuple x y) :
    ∃ k, x = c.req (k - 1) ∧ y = c.req k ∧ (c.pre k).getLast? = some (.release y) := by
  obtain ⟨i, hi, hlast⟩ := h
  by_cases hk : ∃ k, c.thread k = i
  · obtain ⟨k, rfl⟩ := hk
    rw [c.tuple_thread] at hi hlast
    obtain ⟨hH, hN, -⟩ := c.held_twoNames h2 k
    have hx : x = c.req (k - 1) := Finset.singleton_inj.mp (hi.symm.trans hH)
    obtain ⟨p', hp'⟩ := List.getLast?_eq_some_iff.mp hlast
    have hyN : y ∈ names (P (c.thread k)) := by
      obtain ⟨z, hz⟩ := c.wait k
      exact mem_names_of_mem (op := .release y) (by rw [hz, hp']; simp)
    have hyH : y ∉ held (c.pre k) := by
      rw [hp', held_append]
      simp [record]
    rw [hN, Finset.mem_insert, Finset.mem_singleton] at hyN
    rcases hyN with hy | hy
    · exact absurd (by rw [hH, hy]; exact Finset.mem_singleton_self _) hyH
    · exact ⟨k, hx, hy, hlast⟩
  · push Not at hk
    rw [c.tuple_other hk] at hi
    exact absurd hi.symm (Finset.singleton_ne_empty x)

/-- A potential cycle of a `WF`, `NoReacquire` and `TwoNames` program with one weak
endpoint (its prefix does not end with a release) has a reachable tuple. Its strong
edges lie on the cycle without the edge at that endpoint, so E2 applies. -/
theorem Cycle.reaches_of_weak [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (h2 : TwoNames P) (c : Cycle P) (k₀ : Fin (c.len + 2))
    (hk₀ : ∀ b, (c.pre k₀).getLast? ≠ some (.release b)) : Reaches P c.tuple := by
  refine reaches_of_strongAcyclic (wf_prefix wf c.tuple_prefix) (noReacquire_prefix hr c.tuple_prefix)
    c.tuple_prefix (fun i => ?_) c.tuple_heldDisjoint ?_
  · obtain ⟨r, hr'⟩ := c.tuple_prefix i
    exact names_card_of_prefix hr' (h2 i)
  · refine acyclic_of_arc c.req c.req_injective (k₀ - 1) (fun x y h => ?_)
    obtain ⟨k, hx, hy, hlast⟩ := c.strong_tuple h2 h
    refine ⟨k - 1, fun e => ?_, hx, by rw [hy, show k - 1 + 1 = k by abel]⟩
    have hkk : k = k₀ := sub_left_injective e
    exact hk₀ y (by rw [← hkk]; exact hlast)

/-- `Descends` holds for `WF`, `NoReacquire` and `TwoNames` programs. If some endpoint is
weak, E2 reaches the tuple. If all are strong, replace an endpoint by its first wait
when that wait has the same orientation; else replace all of them and reverse the
cycle. -/
theorem descends_twoNames [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (h2 : TwoNames P) : Descends P := by
  intro c
  by_cases hweak : ∃ k, ∀ b, (c.pre k).getLast? ≠ some (.release b)
  · obtain ⟨k, hk⟩ := hweak
    exact ⟨c, c.reaches_of_weak wf hr h2 k hk⟩
  push Not at hweak
  have hfw : ∀ k, ∃ q f g z, P (c.thread k) = q ++ .acquire g :: z ∧ held q = {f} ∧
      q.getLast? = some (.acquire f) := by
    intro k
    obtain ⟨b, hb⟩ := hweak k
    obtain ⟨z, hz⟩ := c.wait k
    obtain ⟨q, f, g, z', hq₁, hq₂, hq₃, -⟩ := firstWait hz (wf _)
      (by rw [(c.held_twoNames h2 k).1]; exact Finset.singleton_ne_empty _) hb
    exact ⟨q, f, g, z', hq₁, hq₂, hq₃⟩
  choose q f g z hq using hfw
  have horient : ∀ k, (f k = c.req (k - 1) ∧ g k = c.req k) ∨
      (f k = c.req k ∧ g k = c.req (k - 1)) := by
    intro k
    obtain ⟨hP, hH, -⟩ := hq k
    have hN := (c.held_twoNames h2 k).2.1
    have hfN : f k ∈ names (P (c.thread k)) := by
      rw [hP, names_append]
      exact Finset.mem_union_left _
        (held_subset_names _ (by rw [hH]; exact Finset.mem_singleton_self _))
    have hgN : g k ∈ names (P (c.thread k)) := by
      rw [hP]
      exact mem_names_of_mem (op := .acquire (g k)) (by simp)
    have hfg : g k ≠ f k := fun h =>
      hr _ _ _ _ hP (by rw [hH, h]; exact Finset.mem_singleton_self _)
    rw [hN, Finset.mem_insert, Finset.mem_singleton] at hfN hgN
    rcases hfN with h1 | h1 <;> rcases hgN with h3 | h3
    · exact absurd (h3.trans h1.symm) hfg
    · exact Or.inl ⟨h1, h3⟩
    · exact Or.inr ⟨h1, h3⟩
    · exact absurd (h3.trans h1.symm) hfg
  by_cases hsame : ∃ k, f k = c.req (k - 1)
  · -- Replace one endpoint by its first wait.
    obtain ⟨k₁, hk₁⟩ := hsame
    have hg₁ : g k₁ = c.req k₁ := by
      rcases horient k₁ with h | h
      · exact h.2
      · exact absurd (h.1.symm.trans hk₁) (c.held_twoNames h2 k₁).2.2.symm
    have hheld' : ∀ k, held (Function.update c.pre k₁ (q k₁) k) = held (c.pre k) := by
      intro k
      by_cases hk : k = k₁
      · subst hk
        rw [Function.update_self, (hq k).2.1, (c.held_twoNames h2 k).1, hk₁]
      · rw [Function.update_of_ne hk]
    obtain ⟨c', k', hk'⟩ : ∃ (c' : Cycle P) (k' : Fin (c'.len + 2)),
        ∀ b, (c'.pre k').getLast? ≠ some (.release b) :=
      ⟨{ len := c.len
         thread := c.thread
         pre := Function.update c.pre k₁ (q k₁)
         req := c.req
         inj := c.inj
         wait := fun k => by
           by_cases hk : k = k₁
           · subst hk
             rw [Function.update_self]
             exact ⟨z k, by rw [(hq k).1, hg₁]⟩
           · rw [Function.update_of_ne hk]
             exact c.wait k
         disjoint := fun k k' hkk' => by
           rw [hheld', hheld']
           exact c.disjoint k k' hkk'
         next := fun k => by
           rw [hheld']
           exact c.next k }, k₁, fun b h => by
        change (Function.update c.pre k₁ (q k₁) k₁).getLast? = _ at h
        rw [Function.update_self, (hq k₁).2.2] at h
        cases h⟩
    exact ⟨c', c'.reaches_of_weak wf hr h2 k' hk'⟩
  · -- Every first wait is reversed: replace all endpoints and reverse the cycle.
    push Not at hsame
    have hrev : ∀ k, f k = c.req k ∧ g k = c.req (k - 1) := fun k =>
      (horient k).resolve_left fun h => hsame k h.1
    obtain ⟨c', k', hk'⟩ : ∃ (c' : Cycle P) (k' : Fin (c'.len + 2)),
        ∀ b, (c'.pre k').getLast? ≠ some (.release b) :=
      ⟨{ len := c.len
         thread := fun k => c.thread (-k)
         pre := fun k => q (-k)
         req := fun k => c.req (-k - 1)
         inj := fun k k' h => neg_injective (c.inj h)
         wait := fun k => ⟨z (-k), by rw [(hq (-k)).1, (hrev (-k)).2]⟩
         disjoint := fun k k' hkk' => by
           rw [(hq (-k)).2.1, (hq (-k')).2.1, (hrev _).1, (hrev _).1, Finset.disjoint_singleton]
           exact fun h => hkk' (neg_injective (c.req_injective h))
         next := fun k => by
           rw [(hq _).2.1, (hrev _).1, show -k - 1 = -(k + 1) by abel]
           exact Finset.mem_singleton_self _ }, 0, fun b h => by
        change (q (-0)).getLast? = _ at h
        rw [(hq _).2.2] at h
        cases h⟩
    exact ⟨c', c'.reaches_of_weak wf hr h2 k' hk'⟩

/-- THEOREM P2. A `WF`, `NoReacquire`, `Balanced` and `TwoNames` program over finitely
many threads reaches a stuck state exactly when it has a potential cycle. -/
theorem stuck_reachable_iff_potentialCycle_twoNames [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF P) (hr : NoReacquire P) (bal : Balanced P) (h2 : TwoNames P) :
    system.closure (Stuck system Final) (root P) ↔ PotentialCycle P :=
  stuck_reachable_iff_potentialCycle_of_descends wf hr bal (descends_twoNames wf hr h2)

/-- Deadlock freedom of `WF`, `NoReacquire`, `Balanced` and `TwoNames` programs is the
absence of a potential cycle. -/
theorem deadlockFree_iff_no_potentialCycle_twoNames [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF P) (hr : NoReacquire P) (bal : Balanced P) (h2 : TwoNames P) :
    DeadlockFree system Final (root P) ↔ ¬PotentialCycle P := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_reachable_iff_potentialCycle_twoNames wf hr bal h2]

end Main

section CheckerTwoNames

variable [DecidableEq L] {n : ℕ}

/-- Stuck reachability of `WF`, `NoReacquire`, `Balanced` and `TwoNames` programs,
decided by the enumeration of `PatternCheck`. -/
theorem stuck_reachable_iff_decide_twoNames {P : Fin n → List (Op L)} (wf : WF P)
    (hr : NoReacquire P) (bal : Balanced P) (h2 : TwoNames P) :
    system.closure (Stuck system Final) (root P) ↔ decide (PotentialCycle P) = true := by
  rw [decide_eq_true_iff]
  exact stuck_reachable_iff_potentialCycle_twoNames wf hr bal h2

end CheckerTwoNames

end Minerva.Process.Deadlock.Pattern

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_restrict

/-- info: 'Minerva.Process.Deadlock.Pattern.potentialCycle_of_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.potentialCycle_of_stuck

/-- info: 'Minerva.Process.Deadlock.Pattern.descends_of_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.descends_of_stuck

/-- info: 'Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle_of_descends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle_of_descends

/-- info: 'Minerva.Process.Deadlock.Pattern.pattern_iff_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.pattern_iff_descends

/-- info: 'Minerva.Process.Deadlock.Pattern.exists_lastEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.exists_lastEmpty

/-- info: 'Minerva.Process.Deadlock.Pattern.episode_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.episode_outside

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_extend

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_of_heldEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_of_heldEmpty

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_of_strongAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_of_strongAcyclic

/-- info: 'Minerva.Process.Deadlock.Pattern.strong_stamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.strong_stamp

/-- info: 'Minerva.Process.Deadlock.Pattern.strongAcyclic_of_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.strongAcyclic_of_reaches

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_iff_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_iff_strong

/-- info: 'Minerva.Process.Deadlock.Pattern.jointlyReachable_iff_strong' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.jointlyReachable_iff_strong

/-- info: 'Minerva.Process.Deadlock.Pattern.firstWait' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.firstWait

/-- info: 'Minerva.Process.Deadlock.Pattern.acyclic_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.acyclic_of_arc

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.held_twoNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.held_twoNames

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.req_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.req_injective

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.strong_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.strong_tuple

/-- info: 'Minerva.Process.Deadlock.Pattern.Cycle.reaches_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.Cycle.reaches_of_weak

/-- info: 'Minerva.Process.Deadlock.Pattern.descends_twoNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.descends_twoNames

/-- info: 'Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle_twoNames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_potentialCycle_twoNames

/-- info: 'Minerva.Process.Deadlock.Pattern.deadlockFree_iff_no_potentialCycle_twoNames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.deadlockFree_iff_no_potentialCycle_twoNames

/-- info: 'Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_decide_twoNames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_decide_twoNames

/-- info: 'Minerva.Process.Deadlock.Pattern.wf_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.wf_prefix

/-- info: 'Minerva.Process.Deadlock.Pattern.noReacquire_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.noReacquire_prefix

/-- info: 'Minerva.Process.Deadlock.Pattern.descends_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.descends_of_nested

/-- info: 'Minerva.Process.Deadlock.Pattern.reaches_iff_strong_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.reaches_iff_strong_local

/-- info: 'Minerva.Process.Deadlock.Pattern.mem_names_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.mem_names_of_mem

/-- info: 'Minerva.Process.Deadlock.Pattern.names_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.names_append

/-- info: 'Minerva.Process.Deadlock.Pattern.held_subset_names' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.held_subset_names

/-- info: 'Minerva.Process.Deadlock.Pattern.names_card_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.names_card_of_prefix
