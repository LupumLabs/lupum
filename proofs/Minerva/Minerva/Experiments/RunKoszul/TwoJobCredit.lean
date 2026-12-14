import Minerva.Experiments.RunKoszul.CreditSummary
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype

/-!
# Two independent reserve–return jobs with a signed helper chain

A merged word is specified by its four-name base order and by the number of
helper events preceding each base name. The helper names are their positions
in `Fin H.length`. All comparisons of actual names are given by `Before`.
A step reverses one comparison and preserves every other comparison in both
directions. The intervening-name lemma proves that its two names are adjacent.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs

/-- The jobs reserve at `ar` and `br` and finish at `af` and `bf`, respectively. -/
inductive Base | ar | af | br | bf deriving DecidableEq, Fintype
open Base

/-- The six interleavings preserving each reserve before its own return. -/
inductive Pattern | aabb | abab | abba | baab | baba | bbaa deriving DecidableEq, Fintype
open Pattern

def rank : Pattern → Base → Nat
  | aabb, ar | abab, ar | abba, ar | baab, br | baba, br | bbaa, br => 0
  | aabb, af | abab, br | abba, br | baab, ar | baba, ar | bbaa, bf => 1
  | aabb, br | abab, af | abba, bf | baab, af | baba, bf | bbaa, ar => 2
  | aabb, bf | abab, bf | abba, af | baab, bf | baba, af | bbaa, af => 3

private theorem ranks : ∀ p e, rank p e < 4 := by decide
theorem rank_inj : ∀ p e f, rank p e = rank p f → e = f := by decide
theorem ranks_full : ∀ p (k : Fin 4), ∃ e, rank p e = k.val := by decide
theorem precedence : ∀ p, rank p ar < rank p af ∧ rank p br < rank p bf := by decide

/-- The gap of a named base event counts helpers strictly before that event. -/
structure Order where
  pattern : Pattern
  gap : Base → Nat

structure Ordered (n : Nat) (o : Order) : Prop where
  bound : ∀ e, o.gap e ≤ n
  mono : ∀ {e f}, rank o.pattern e ≤ rank o.pattern f → o.gap e ≤ o.gap f

/-- One name per occurrence, even when charges agree. -/
inductive Name (n : Nat) | base (e : Base) | helper (i : Fin n) deriving DecidableEq

def Before {n : Nat} (o : Order) : Name n → Name n → Prop
  | .base e, .base f => rank o.pattern e < rank o.pattern f
  | .base e, .helper t => o.gap e ≤ t.val
  | .helper t, .base e => t.val < o.gap e
  | .helper t, .helper u => t.val < u.val

private theorem before_asymm {n : Nat} {o : Order} {x y : Name n}
    (h : Before o x y) : ¬ Before o y x := by
  cases x <;> cases y <;> simp only [Before] at * <;> omega

theorem before_trans {n : Nat} {o : Order} (ord : Ordered n o) {x y z : Name n}
    (h : Before o x y) (j : Before o y z) : Before o x z := by
  cases x with
  | base e =>
    cases y with
    | base f =>
      cases z with
      | base g => exact Nat.lt_trans h j
      | helper i => exact le_trans (ord.mono (Nat.le_of_lt h)) j
    | helper i =>
      cases z with
      | helper u => exact Nat.le_trans h (Nat.le_of_lt j)
      | base f =>
        change rank _ e < rank _ f
        by_contra! k
        have := ord.mono k
        change _ ≤ i.val at h
        change i.val < _ at j
        omega
  | helper i =>
    cases y with
    | base e =>
      cases z with
      | base f => exact Nat.lt_of_lt_of_le h (ord.mono (Nat.le_of_lt j))
      | helper u => exact Nat.lt_of_lt_of_le h j
    | helper t =>
      cases z <;> exact Nat.lt_trans h j

/-- Every two names obey the trichotomy of a literal linear order. -/
theorem before_trichotomy {n} (o : Order) (x y : Name n) :
    Before o x y ∨ x = y ∨ Before o y x := by
  cases x with
  | base e =>
    cases y with
    | base f =>
      rcases Nat.lt_trichotomy (rank o.pattern e) (rank o.pattern f) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Name.base (rank_inj _ _ _ h)))
      · exact Or.inr (Or.inr h)
    | helper i =>
      rcases le_or_gt (o.gap e) i.val with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | helper i =>
    cases y with
    | base e =>
      rcases Nat.lt_or_ge i.val (o.gap e) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    | helper u =>
      rcases Nat.lt_trichotomy i.val u.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Name.helper (Fin.ext h)))
      · exact Or.inr (Or.inr h)

private theorem pattern_of_positions (f : Base → Nat) (inj : Function.Injective f)
    (a : f ar < f af) (b : f br < f bf) : ∃ p, ∀ e g, rank p e < rank p g ↔ f e < f g := by
  have ab : f ar ≠ f br := fun h => (by decide : ar ≠ br) (inj h)
  have afb : f af ≠ f br := fun h => (by decide : af ≠ br) (inj h)
  have abf : f ar ≠ f bf := fun h => (by decide : ar ≠ bf) (inj h)
  have aff : f af ≠ f bf := fun h => (by decide : af ≠ bf) (inj h)
  refine ⟨if f af < f br then aabb else if f bf < f ar then bbaa else
            if f ar < f br then (if f af < f bf then abab else abba)
            else (if f af < f bf then baab else baba), ?_⟩
  intro e g
  repeat' split
  all_goals cases e <;> cases g <;> simp only [rank] <;> omega

private theorem initial_segment {n : Nat} (P : Fin n → Prop)
    (down : ∀ i j : Fin n, i.val < j.val → P j → P i) :
    ∃ k ≤ n, ∀ i : Fin n, i.val < k ↔ P i := by
  classical
  by_cases all : ∀ i, P i
  · exact ⟨n,le_rfl,fun i => iff_of_true i.isLt (all i)⟩
  obtain ⟨j,hj⟩ := not_forall.mp all
  let failed (t : Nat) := ∃ ht : t < n, ¬P ⟨t,ht⟩
  have existsFailure : ∃ t, failed t := ⟨j.val,j.isLt,hj⟩
  let k := Nat.find existsFailure
  obtain ⟨kn,miss⟩ := Nat.find_spec existsFailure
  refine ⟨k, Nat.le_of_lt kn, fun i => ⟨?_, ?_⟩⟩
  · intro less
    by_contra! no
    exact (Nat.find_min existsFailure less) ⟨i.isLt,no⟩
  · intro hit
    by_contra! ge
    rcases Nat.eq_or_lt_of_le ge with eq | smaller
    · have same : (⟨k,kn⟩ : Fin n) = i := Fin.ext eq
      exact miss (same ▸ hit)
    · exact miss (down _ _ smaller hit)

/-- Every assignment of distinct physical word positions respecting the three chains
has these coordinates, with exactly the same order on every pair of named occurrences. -/
theorem represents_positions {n : Nat} (pos : Name n → Nat) (inj : Function.Injective pos)
    (a : pos (.base ar) < pos (.base af)) (b : pos (.base br) < pos (.base bf))
    (helpers : ∀ i j : Fin n, i.val < j.val → pos (.helper i) < pos (.helper j)) :
    ∃ o : Order, Ordered n o ∧ ∀ x y : Name n, Before o x y ↔ pos x < pos y := by
  obtain ⟨p,base⟩ := pattern_of_positions (fun e => pos (.base e))
    (fun _ _ h => Name.base.inj (inj h)) a b
  have boundaries (e : Base) := initial_segment (fun i : Fin n => pos (.helper i) < pos (.base e))
    (fun i j h earlier => Nat.lt_trans (helpers i j h) earlier)
  choose gap bound boundary using boundaries
  let o : Order := ⟨p,gap⟩
  refine ⟨o, ⟨bound, ?_⟩, ?_⟩
  · intro e f first
    rcases Nat.eq_or_lt_of_le first with same | strict
    · exact le_of_eq (congrArg gap (rank_inj p e f same))
    · by_contra! smaller
      change gap f < gap e at smaller
      let i : Fin n := ⟨gap f, lt_of_lt_of_le smaller (bound e)⟩
      have before := (boundary e i).mp smaller
      have after := (boundary f i).mpr (Nat.lt_trans before ((base e f).mp strict))
      exact Nat.lt_irrefl _ after
  · intro x y
    cases x with
    | base e =>
      cases y with
      | base f => exact base e f
      | helper i =>
        change gap e ≤ i.val ↔ _
        have neq : pos (.base e) ≠ pos (.helper i) := by
          intro h
          cases inj h
        have cut := boundary e i
        omega
    | helper i =>
      cases y with
      | base e => exact boundary e i
      | helper j =>
        change i.val < j.val ↔ _
        refine ⟨helpers i j, ?_⟩
        intro earlier
        by_contra! ge
        rcases Nat.eq_or_lt_of_le ge with same | strict
        · obtain rfl : j = i := Fin.ext same
          exact Nat.lt_irrefl _ earlier
        · exact Nat.lt_asymm earlier (helpers j i strict)

/-- Every comparison except the named pair is preserved in both directions. -/
structure Exchange {n : Nat} (o q : Order) (x y : Name n) : Prop where
  old : Before o x y
  new : Before q y x
  forward : ∀ u v, Before o u v → Before q u v ∨ (u = x ∧ v = y)
  backward : ∀ u v, Before q u v → Before o u v ∨ (u = y ∧ v = x)

theorem Exchange.symm {n} {o q} {x y : Name n} (s : Exchange o q x y) : Exchange q o y x :=
  ⟨s.new, s.old, s.backward, s.forward⟩

/-- No named event lies between the two exchanged names in the old word. -/
theorem Exchange.adjacent {n} {o q} {x y : Name n} (s : Exchange o q x y) (ord : Ordered n q)
    (z : Name n) (xz : Before o x z) (zy : Before o z y) : False := by
  rcases s.forward _ _ xz with h | ⟨_, rfl⟩
  · rcases s.forward _ _ zy with k | ⟨rfl, _⟩
    · exact before_asymm s.new (before_trans ord h k)
    · exact before_asymm xz xz
  · exact before_asymm zy zy

/-- The three independent chains are the A job, the B job and the named helper chain. -/
def chain {n} : Name n → Fin 3
  | .base ar | .base af => 0
  | .base br | .base bf => 1
  | .helper _ => 2

/-- Each admitted exchange is declared by the disjoint-chain precedence model. -/
theorem Exchange.different_chains {n} {o q} {x y : Name n} (sw : Exchange o q x y) :
    chain x ≠ chain y := by
  have old := sw.old
  have new := sw.new
  cases x with
  | helper i =>
    cases y with
    | base f => cases f <;> simp [chain]
    | helper t => exact (before_asymm (o := o) (x := .helper i) (y := .helper t) old new).elim
  | base e =>
    cases y with
    | helper i => cases e <;> simp [chain]
    | base f =>
      cases e <;> cases f <;> simp [chain,Before] at * <;>
        have ho := precedence o.pattern <;> have hq := precedence q.pattern <;> omega

/-- Bounds and gap checks for exact prefix counts in an ordered merge. -/
structure Cut (n : Nat) (o : Order) (k t : Nat) : Prop where
  baseBound : k ≤ 4
  helperBound : t ≤ n
  gaps : ∀ e, (rank o.pattern e < k → o.gap e ≤ t) ∧ (k ≤ rank o.pattern e → t ≤ o.gap e)

def InPrefix {n} (o : Order) (k t : Nat) : Name n → Prop
  | .base e => rank o.pattern e < k
  | .helper i => i.val < t

/-- A cut has bounded counts and every selected name precedes every unselected name. -/
theorem cut_iff_prefix {n o k t} (ord : Ordered n o) :
    Cut n o k t ↔ k ≤ 4 ∧ t ≤ n ∧
      ∀ x y : Name n, InPrefix o k t x → ¬InPrefix o k t y → Before o x y := by
  constructor
  · intro cut
    refine ⟨cut.baseBound, cut.helperBound, ?_⟩
    intro x y hx hy
    cases x with
    | base e =>
      cases y with
      | base f => simp only [InPrefix,Before] at *; omega
      | helper i =>
        exact le_trans ((cut.gaps e).1 hx) (Nat.le_of_not_gt hy)
    | helper i =>
      cases y with
      | base e => exact lt_of_lt_of_le hx ((cut.gaps e).2 (Nat.le_of_not_gt hy))
      | helper u => simp only [InPrefix,Before] at *; omega
  · rintro ⟨hk, ht, ordered⟩
    refine ⟨hk, ht, fun e => ?_⟩
    constructor
    · intro earlier
      by_contra! over
      let i : Fin n := ⟨t,lt_of_lt_of_le over (ord.bound e)⟩
      exact Nat.not_le_of_gt over (ordered (.base e) (.helper i) earlier (Nat.lt_irrefl t))
    · intro later
      by_contra! early
      let i : Fin n := ⟨o.gap e,lt_of_lt_of_le early ht⟩
      exact Nat.lt_irrefl _ (ordered (.helper i) (.base e) early (Nat.not_lt.mpr later))

/-- A job contributes its nonnegative footprint between its reserve and exact return. -/
def baseLoad (p : Pattern) (a b : Load) (k : Nat) : Load :=
  (if rank p ar < k ∧ k ≤ rank p af then a else 0) +
  (if rank p br < k ∧ k ≤ rank p bf then b else 0)

structure Legal (H : List Load) (a b cap : Load) (o : Order) : Prop where
  ordered : Ordered H.length o
  fits : ∀ {k t}, Cut H.length o k t → baseLoad o.pattern a b k + prefixLoad H t ≤ cap

/-- Both incident words must be admitted. Their only changing comparison is a named adjacent swap. -/
def Step (H : List Load) (a b cap : Load) (o q : Order) : Prop :=
  Legal H a b cap o ∧ Legal H a b cap q ∧ ∃ x y : Name H.length, Exchange o q x y

abbrev Path (H : List Load) (a b cap : Load) := Relation.ReflTransGen (Step H a b cap)

def parked (p : Pattern) (j : Nat) : Order := ⟨p, fun _ => j⟩

/-- The helper is appended intact after the serial A-then-B and B-then-A words. -/
def Connected (H : List Load) (a b cap : Load) : Prop :=
  Path H a b cap (parked aabb 0) (parked bbaa 0)

private theorem step_symm {H a b c o q} (s : Step H a b c o q) : Step H a b c q o := by
  obtain ⟨l, r, x, y, h⟩ := s
  exact ⟨r, l, y, x, h.symm⟩

private theorem path_symm {H a b c o q} (h : Path H a b c o q) : Path H a b c q o := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact Relation.ReflTransGen.head (step_symm s) ih

/-- The first loss of a named comparison yields its actual exchange and the preceding path. -/
private theorem crossed {H a b c s f} {x y : Name H.length} (path : Path H a b c s f)
    (start : Before s x y) (finish : ¬ Before f x y) :
    ∃ o q, Path H a b c s o ∧ Legal H a b c o ∧ Legal H a b c q ∧ Exchange o q x y := by
  induction path with
  | refl => exact (finish start).elim
  | @tail m e hist step ih =>
    by_cases h : Before m x y
    · obtain ⟨l, r, u, v, sw⟩ := step
      rcases sw.forward _ _ h with h' | ⟨rfl, rfl⟩
      · exact (finish h').elim
      · exact ⟨m, e, hist, l, r, sw⟩
    · exact ih h

private theorem cut_at_base {n o} (ord : Ordered n o) (e : Base) :
    Cut n o (rank o.pattern e) (o.gap e) :=
  ⟨Nat.le_of_lt (ranks _ _), ord.bound e,
    fun _ => ⟨fun h => ord.mono (Nat.le_of_lt h), fun h => ord.mono h⟩⟩

private theorem add_mono {a b c d : Load} (ab : a ≤ b) (cd : c ≤ d) : a + c ≤ b + d := by
  change a.1 ≤ b.1 ∧ a.2 ≤ b.2 at ab
  change c.1 ≤ d.1 ∧ c.2 ≤ d.2 at cd
  change a.1 + c.1 ≤ b.1 + d.1 ∧ a.2 + c.2 ≤ b.2 + d.2
  omega

private theorem load_at_return (p : Pattern) {a b : Load} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ≤ baseLoad p a b (rank p af) ∧ b ≤ baseLoad p a b (rank p bf) := by
  have aBound : a ≤ a + b := by simpa using add_mono (le_refl a) hb
  have bBound : b ≤ a + b := by simpa using add_mono ha (le_refl b)
  cases p <;> simp [baseLoad, rank, aBound, bBound]

private theorem advance_return {H a b c s o} (path : Path H a b c s o)
    (start : ∀ e (i : Fin H.length), Before s (.base e) (.helper i))
    (e : Base) (i : Fin H.length) (advanced : i.val < o.gap e) :
    ∃ q, Legal H a b c q ∧ q.gap e = i.val + 1 := by
  obtain ⟨u, q, _, lu, lq, sw⟩ := crossed path (start e i) (Nat.not_le.mpr advanced)
  refine ⟨q, lq, ?_⟩
  have hi : i.val < q.gap e := sw.new
  by_contra! ne
  have hj : i.val + 1 < q.gap e := by omega
  let next : Fin H.length := ⟨i.val + 1, lt_of_lt_of_le hj (lq.ordered.bound e)⟩
  exact sw.symm.adjacent lu.ordered (.helper next) (Nat.lt_succ_self _) hj

private theorem helper_peak_bound {H : List Load} {j : Nat} {s : Load} :
    peak (H.take j) ≤ s ↔ ∀ t ≤ min j H.length, prefixLoad H t ≤ s := by
  rw [peak_le_iff_prefix]
  simp only [List.length_take, prefixLoad, List.take_take]
  constructor <;> intro h t ht
  · simpa [Nat.min_eq_left (le_trans ht (Nat.min_le_left _ _))] using h t ht
  · simpa [Nat.min_eq_left (le_trans ht (Nat.min_le_left _ _))] using h t ht

private theorem reserve_data {H a b c o q} (lo : Legal H a b c o) (lq : Legal H a b c q)
    (sw : Exchange o q (Name.base ar : Name H.length) (.base br)) :
    rank o.pattern ar = 0 ∧ rank o.pattern br = 1 ∧ o.gap ar = o.gap br := by
  have order : rank o.pattern ar < rank o.pattern br := sw.old
  have noA : ¬ (rank o.pattern ar < rank o.pattern af ∧ rank o.pattern af < rank o.pattern br) :=
    fun h => sw.adjacent lq.ordered (.base af) h.1 h.2
  have small : rank o.pattern ar = 0 ∧ rank o.pattern br = 1 := by
    cases h : o.pattern <;> simp [h, rank] at *
  refine ⟨small.1, small.2, ?_⟩
  have hle := lo.ordered.mono (Nat.le_of_lt order)
  by_contra! different
  have strict : o.gap ar < o.gap br := by omega
  let i : Fin H.length := ⟨o.gap ar, lt_of_lt_of_le strict (lo.ordered.bound br)⟩
  exact sw.adjacent lq.ordered (.helper i) (Nat.le_refl _) strict

/-- Necessity uses one reserve crossing and the histories of both returns for every earlier helper. -/
theorem necessary {H a b c} (ha : 0 ≤ a) (hb : 0 ≤ b) (endpoints : a ⊔ b ≤ c)
    (path : Connected H a b c) :
    ∃ j ≤ H.length, (prefixPoint H j).activation ≤ c - (a ⊔ b) ∧
      (prefixPoint H j).load ≤ c - a - b := by
  obtain ⟨o,q,hist,lo,lq,sw⟩ := crossed path (x := .base ar) (y := .base br) (by change 0 < 2; decide) (by change ¬2 < 0; decide)
  obtain ⟨hA,hB,eq⟩ := reserve_data lo lq sw
  let j := o.gap br
  have hj : j ≤ H.length := lo.ordered.bound br
  have jobs : 2 ≤ rank o.pattern af ∧ 2 ≤ rank o.pattern bf := by
    cases hp : o.pattern <;> simp [hp,rank] at *
  have lateA : j ≤ o.gap af := lo.ordered.mono (by omega)
  have lateB : j ≤ o.gap bf := lo.ordered.mono (by omega)
  have fullCut : Cut H.length o 2 j := by
    refine ⟨by decide, hj, fun e => ?_⟩
    cases e <;> simp [hA,hB,j,eq,show ¬rank o.pattern af < 2 by omega,
      show ¬rank o.pattern bf < 2 by omega, jobs.1,jobs.2,lateA,lateB] at *
  have both : baseLoad o.pattern a b 2 = a + b := by simp [baseLoad,hA,hB,jobs.1,jobs.2]
  have joint := lo.fits fullCut
  rw [both] at joint
  refine ⟨j,hj,?_,?_⟩
  · apply helper_peak_bound.mpr
    intro t ht
    have tj : t ≤ j := le_trans ht (Nat.min_le_left _ _)
    cases t with
    | zero =>
      apply add_le_iff_le_sub.mp
      simpa [prefixLoad] using endpoints
    | succ t =>
      let i : Fin H.length := ⟨t, by omega⟩
      have start : ∀ e (u : Fin H.length), Before (parked aabb 0) (.base e) (.helper u) :=
        fun _ _ => Nat.zero_le _
      obtain ⟨qa,la,gA⟩ := advance_return hist start af i (by change t < o.gap af; omega)
      obtain ⟨qb,lb,gB⟩ := advance_return hist start bf i (by change t < o.gap bf; omega)
      have lookup (v : Order) (lv : Legal H a b c v) (e : Base) :=
        lv.fits (cut_at_base lv.ordered e)
      have xa := lookup qa la af
      have xb := lookup qb lb bf
      rw [gA] at xa
      rw [gB] at xb
      have aBound := le_trans (add_mono (load_at_return qa.pattern ha hb).1 (le_refl _)) xa
      have bBound := le_trans (add_mono (load_at_return qb.pattern ha hb).2 (le_refl _)) xb
      change a + prefixLoad H (t+1) ≤ c at aBound
      change b + prefixLoad H (t+1) ≤ c at bBound
      apply add_le_iff_le_sub.mp
      rw [add_comm, add_sup_load, sup_le_iff]
      exact ⟨by simpa only [add_comm a (prefixLoad H (t+1))] using aBound,
        by simpa only [add_comm b (prefixLoad H (t+1))] using bBound⟩
  · change prefixLoad H j ≤ c - a - b
    apply add_le_iff_le_sub.mp
    apply add_le_iff_le_sub.mp
    simpa [add_assoc] using joint

private theorem exchange_of_kept {n} {o q} {x y : Name n}
    (old : Before o x y) (new : Before q y x)
    (kept : ∀ u v, ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → (Before o u v ↔ Before q u v)) :
    Exchange o q x y := by
  refine ⟨old,new,?_,?_⟩
  · intro u v h
    by_cases same : u = x ∧ v = y
    · exact Or.inr same
    · exact Or.inl ((kept u v same (by rintro ⟨rfl,rfl⟩; exact before_asymm old h)).mp h)
  · intro u v h
    by_cases same : u = y ∧ v = x
    · exact Or.inr same
    · exact Or.inl ((kept u v (by rintro ⟨rfl,rfl⟩; exact before_asymm new h) same).mpr h)

private theorem helper_exchange {n} {o q : Order} {e} (i : Fin n) (patterns : o.pattern = q.pattern)
    (old : o.gap e = i.val) (new : q.gap e = i.val + 1)
    (rest : ∀ f, f ≠ e → o.gap f = q.gap f) : Exchange o q (.base e) (.helper i) := by
  apply exchange_of_kept (o := o) (q := q) (x := .base e) (y := .helper i)
    (show o.gap e ≤ i.val by omega) (show i.val < q.gap e by omega)
  intro u v ne rev
  cases u with
  | base f =>
    cases v with
    | base g => simp [Before,patterns]
    | helper t =>
      change o.gap f ≤ t.val ↔ q.gap f ≤ t.val
      by_cases eq : f = e
      · subst f
        have diff : t.val ≠ i.val := fun h => ne ⟨rfl, congrArg Name.helper (Fin.ext h)⟩
        omega
      · rw [rest f eq]
  | helper t =>
    cases v with
    | base f =>
      change t.val < o.gap f ↔ t.val < q.gap f
      by_cases eq : f = e
      · subst f
        have diff : t.val ≠ i.val := fun h => rev ⟨congrArg Name.helper (Fin.ext h), rfl⟩
        omega
      · rw [rest f eq]
    | helper u => rfl

private def PatternExchange (p q : Pattern) (x y : Base) : Prop :=
  rank p x < rank p y ∧ rank q y < rank q x ∧
    ∀ u v, ¬ (u = x ∧ v = y) → ¬ (u = y ∧ v = x) → (rank p u < rank p v ↔ rank q u < rank q v)

private instance (p q : Pattern) (x y : Base) : Decidable (PatternExchange p q x y) := by
  unfold PatternExchange
  infer_instance

private theorem base_exchange {n p q x y} (sw : PatternExchange p q x y) (j : Nat) :
    Exchange (parked p j) (parked q j) (Name.base x : Name n) (.base y) := by
  apply exchange_of_kept (n := n) (o := parked p j) (q := parked q j) (x := .base x) (y := .base y) sw.1 sw.2.1
  intro u v ne rev
  cases u with
  | base u =>
    cases v with
    | base v => exact sw.2.2 u v (by simpa using ne) (by simpa using rev)
    | helper _ => rfl
  | helper _ => cases v <;> rfl

private theorem base_bound (p : Pattern) (k : Nat) {a b : Load} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    baseLoad p a b k ≤ a+b := by
  unfold baseLoad
  apply add_mono <;> split <;> first | assumption | rfl

private theorem serial_bound {p k} {a b : Load} (ha : 0 ≤ a) (serial : p = aabb ∨ p = bbaa)
    (bound : k ≤ 4) : baseLoad p a b k ≤ a ⊔ b := by
  have hz : (0 : Load) ≤ a ⊔ b := ha.trans le_sup_left
  obtain hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases serial with rfl | rfl <;> rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp [baseLoad,rank,hz,le_sup_left,le_sup_right]

private theorem load_start (p : Pattern) (a b : Load) : baseLoad p a b 0 = 0 := by
  simp [baseLoad]

private theorem load_done (p : Pattern) (a b : Load) : baseLoad p a b 4 = 0 := by
  cases p <;> simp [baseLoad,rank]

private theorem legal_serial {H a b c j o} (ha : 0 ≤ a) (serial : o.pattern = aabb ∨ o.pattern = bbaa)
    (ord : Ordered H.length o) (short : ∀ e, o.gap e ≤ j) (tailFits : peak H ≤ c)
    (active : ∀ t ≤ j, (a ⊔ b) + prefixLoad H t ≤ c) : Legal H a b c o := by
  refine ⟨ord, ?_⟩
  intro k t cut
  have hk := cut.baseBound
  by_cases tBefore : t ≤ j
  · exact (add_mono (serial_bound ha serial hk) (le_refl _)).trans (active t tBefore)
  · have done : k = 4 := by
      by_contra! ne
      obtain ⟨e,he⟩ := ranks_full o.pattern ⟨k,by omega⟩
      have := (cut.gaps e).2 (le_of_eq he.symm)
      have := short e
      omega
    simpa [done,load_done] using (prefixLoad_le_peak H cut.helperBound).trans tailFits

private theorem legal_parked {H a b c j} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : j ≤ H.length)
    (tailFits : peak H ≤ c) (credit : (a+b) + prefixLoad H j ≤ c) (p : Pattern) :
    Legal H a b c (parked p j) := by
  refine ⟨⟨fun _ => hj, fun _ => le_rfl⟩, ?_⟩
  intro k t cut
  have hk := cut.baseBound
  by_cases zero : k = 0
  · simpa [zero,parked,load_start] using (prefixLoad_le_peak H cut.helperBound).trans tailFits
  by_cases done : k = 4
  · simpa [done,parked,load_done] using (prefixLoad_le_peak H cut.helperBound).trans tailFits
  obtain ⟨first,hf⟩ := ranks_full p 0
  obtain ⟨next,hn⟩ := ranks_full p ⟨k,by omega⟩
  have lower : j ≤ t := (cut.gaps first).1 (by change rank p first < k; change rank p first = 0 at hf; omega)
  have upper : t ≤ j := (cut.gaps next).2 (le_of_eq hn.symm)
  obtain rfl : t = j := le_antisymm upper lower
  exact (add_mono (base_bound p k ha hb) (le_refl _)).trans credit

/-- The next helper is just after the first `k` base names and before the remaining names. -/
private def stage (p : Pattern) (i k : Nat) : Order :=
  ⟨p,fun e => if rank p e < k then i else i+1⟩

private theorem stage_ordered {n i} (bound : i+1 ≤ n) (p k) : Ordered n (stage p i k) := by
  constructor
  · intro e
    simp only [stage]
    split <;> omega
  · intro e f h
    change rank p e ≤ rank p f at h
    simp only [stage]
    split <;> split <;> omega

private theorem stage_zero (p i) : stage p i 0 = parked p (i+1) := by simp [stage,parked]
private theorem stage_four (p i) : stage p i 4 = parked p i := by simp [stage,parked,ranks]

private theorem slide {H a b c j} (ha : 0 ≤ a) (hj : j ≤ H.length) (tailFits : peak H ≤ c)
    (active : ∀ t ≤ j, (a ⊔ b) + prefixLoad H t ≤ c) {p : Pattern} (serial : p = aabb ∨ p = bbaa)
    {i} (bound : i+1 ≤ j) {k} (hk : k < 4) :
    Step H a b c (stage p i (k+1)) (stage p i k) := by
  have leg (m : Nat) : Legal H a b c (stage p i m) := by
    apply legal_serial ha serial (stage_ordered (bound.trans hj) p m) _ tailFits active
    intro e
    simp only [stage]
    split <;> omega
  obtain ⟨e,he⟩ := ranks_full p ⟨k,hk⟩
  change rank p e = k at he
  let t : Fin H.length := ⟨i,by omega⟩
  refine ⟨leg _,leg _,.base e,.helper t, helper_exchange t rfl ?_ ?_ ?_⟩
  · simp [stage,he,t]
  · simp [stage,he,t]
  · intro f different
    have : rank p f ≠ k := fun h => different (rank_inj _ _ _ (h.trans he.symm))
    simp only [stage]
    split <;> split <;> omega

private theorem park_path {H a b c j} (ha : 0 ≤ a) (hj : j ≤ H.length) (tailFits : peak H ≤ c)
    (active : ∀ t ≤ j, (a ⊔ b) + prefixLoad H t ≤ c) {p : Pattern} (serial : p = aabb ∨ p = bbaa) :
    ∀ i ≤ j, Path H a b c (parked p 0) (parked p i) := by
  intro i bound
  induction i with
  | zero => exact .refl
  | succ i ih =>
    have path := ih (by omega)
    rw [← stage_four p i] at path
    have advance (k : Nat) (small : k < 4) := slide ha hj tailFits active serial bound small
    have moved := (((path.tail (advance 3 (by decide))).tail (advance 2 (by decide))).tail
      (advance 1 (by decide))).tail (advance 0 (by decide))
    simpa [stage_zero] using moved

/-- Sufficiency slides each selected named helper over the four serial base names,
    exchanges the jobs in four adjacent swaps, and reverses the slides at the target. -/
theorem sufficient {H a b c} (ha : 0 ≤ a) (hb : 0 ≤ b) (tailFits : peak H ≤ c)
    {j} (hj : j ≤ H.length) (activation : (prefixPoint H j).activation ≤ c - (a ⊔ b))
    (credit : (prefixPoint H j).load ≤ c - a - b) : Connected H a b c := by
  have active (t : Nat) (ht : t ≤ j) : (a ⊔ b) + prefixLoad H t ≤ c :=
    add_le_iff_le_sub.mpr (helper_peak_bound.mp activation t (le_min ht (ht.trans hj)))
  have joint : (a+b) + prefixLoad H j ≤ c := by
    rw [add_assoc]
    apply add_le_iff_le_sub.mpr
    exact add_le_iff_le_sub.mpr credit
  have swap {p q x y} (h : PatternExchange p q x y) :
      Step H a b c (parked p j) (parked q j) :=
    ⟨legal_parked ha hb hj tailFits joint p, legal_parked ha hb hj tailFits joint q,
     .base x,.base y,base_exchange h j⟩
  have first := park_path ha hj tailFits active (p := aabb) (Or.inl rfl) j le_rfl
  have last := park_path ha hj tailFits active (p := bbaa) (Or.inr rfl) j le_rfl
  have one := first.tail (swap (by decide : PatternExchange aabb abab af br))
  have two := one.tail (swap (by decide : PatternExchange abab baab ar br))
  have three := two.tail (swap (by decide : PatternExchange baab baba af bf))
  have four := three.tail (swap (by decide : PatternExchange baba bbaa ar bf))
  exact four.trans (path_symm last)

/-- The two serial orders have the same exact admission threshold, including the helper tail. -/
theorem serial_legal_iff {H a b cap p} (ha : 0 ≤ a) (serial : p = aabb ∨ p = bbaa) :
    Legal H a b cap (parked p 0) ↔ (a ⊔ b) ⊔ peak H ≤ cap := by
  constructor
  · intro legal
    have start {k : Nat} (hk : k ≤ 4) : Cut H.length (parked p 0) k 0 :=
      ⟨hk, Nat.zero_le _, fun _ => ⟨fun _ => le_rfl, fun _ => le_rfl⟩⟩
    have one := legal.fits (start (k := 1) (by decide))
    have three := legal.fits (start (k := 3) (by decide))
    apply sup_le
    · rcases serial with rfl | rfl <;> simp [baseLoad,parked,rank,prefixLoad] at one three <;>
        exact sup_le (by assumption) (by assumption)
    · apply peak_le_iff_prefix.mpr
      intro t ht
      have after : Cut H.length (parked p 0) 4 t := by
        refine ⟨le_rfl, ht, fun e => ?_⟩
        have := ranks p e
        simp [parked, show ¬4 ≤ rank p e by omega]
      simpa [parked,load_done] using legal.fits after
  · intro fits
    obtain ⟨base,tail⟩ := sup_le_iff.mp fits
    apply legal_serial (j := 0) ha serial ⟨fun _ => Nat.zero_le _,fun _ => le_rfl⟩
      (fun _ => le_rfl) tail
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    simpa [prefixLoad] using base

/-- Exact connectivity of the two appended serial endpoints, under their common peak cap. -/
theorem connected_iff {H a b cap} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fits : (a ⊔ b) ⊔ peak H ≤ cap) :
    Connected H a b cap ↔ ∃ j ≤ H.length, (prefixPoint H j).activation ≤ cap - (a ⊔ b) ∧
      (prefixPoint H j).load ≤ cap - a - b := by
  constructor
  · exact necessary ha hb (sup_le_iff.mp fits).1
  · rintro ⟨j,hj,active,credit⟩
    exact sufficient ha hb (sup_le_iff.mp fits).2 hj active credit

/-- The checked helper-summary predicate decides the named path under common endpoint admission. -/
theorem connected_iff_credit {H a b cap} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (fits : (a ⊔ b) ⊔ peak H ≤ cap) :
    Connected H a b cap ↔ TwoJobCredit H a b cap := connected_iff ha hb fits

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.rank_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_inj

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.ranks_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ranks_full

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.precedence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms precedence

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.before_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms before_trans

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Exchange.symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Exchange.symm

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.before_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms before_trichotomy

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Exchange.adjacent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exchange.adjacent

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.Exchange.different_chains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Exchange.different_chains

/-- info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.cut_iff_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cut_iff_prefix

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.serial_legal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms serial_legal_iff

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.necessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessary

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sufficient

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.connected_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connected_iff

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.connected_iff_credit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms connected_iff_credit

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.represents_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms represents_positions

end Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs
