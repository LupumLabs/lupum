import Anna.Join
import Anna.Syntax

/-! A compact list is either empty or starts with an item. A comma
    requires another item. Each writer has its own upper bound. -/

set_option autoImplicit false

open Aeneas Aeneas.Std
open Anna.Paths Anna.Search Anna.Overlap Anna.Pairs

namespace Anna.Lists

def Elements (a : Language) : Prop := ∀ ⦃x⦄, a x → Syntax.Element x

def Branch (stop : Bytes) (start : Std.U8) (a tail : Language) : Language :=
  fun xs => xs = stop ∨ ∃ x ys, a x ∧ tail ys ∧ start :: (x ++ ys) = xs

def Rest (a : Language) : Nat → Language
  | 0 => fun xs => xs = [93#u8]
  | n + 1 => Branch [93#u8] 44#u8 a (Rest a n)

def ListOf (a : Language) : Nat → Language
  | 0 => fun xs => xs = [91#u8, 93#u8]
  | n + 1 => Branch [91#u8, 93#u8] 91#u8 a (Rest a n)

def restBest (x : Best) : Nat → Best
  | 0 => .same 1
  | k + 1 => (Best.same 1).union ((x.seq (restBest x k)).shift 1)

def listBest (x : Best) : Nat → Best
  | 0 => .same 2
  | k + 1 => (Best.same 2).union ((x.seq (restBest x k)).shift 1)

variable {a b : Language} {x : Best} {m n : Nat}

private theorem stops {xs ys u : Bytes} (left : Syntax.Element xs)
    (right : Syntax.Element ys) (tail : Rest a m u) : Stops xs ys u := by
  rintro d more rfl first
  have no := Syntax.element_limit left right
  cases m with
  | zero =>
    change u = _ at tail
    subst u
    have eq := (List.cons_prefix_cons.mp first).1
    exact no.2.1 (by rw [eq]; rfl)
  | succ m =>
    rcases tail with rfl | ⟨_, _, _, _, rfl⟩
    · exact no.2.1 (by rw [(List.cons_prefix_cons.mp first).1]; rfl)
    · exact no.1 (by rw [(List.cons_prefix_cons.mp first).1]; rfl)

private theorem separated (left : Elements a) (right : Elements b) :
    Delimited (both a b) (both (Rest a m) (Rest b n)) := by
  apply Pairs.delimited
  intro x y u v pair tail
  exact ⟨stops (left pair.1) (right pair.2) tail.1, stops (right pair.2) (left pair.1) tail.2⟩

/-- A stop on only one side can share at most the stop itself.
    Stopping on both sides always realizes those bytes. -/
private theorem branch (stop : Bytes) (start : Std.U8) (left : Elements a)
    (right : Elements b) (item : Exact (both a b) x) {y : Best}
    (tail : Exact (both (Rest a m) (Rest b n)) y) :
    Exact (both (Branch stop start a (Rest a m)) (Branch stop start b (Rest b n)))
      ((Best.same stop.length).union ((x.seq y).shift 1)) := by
  let r := join (fixed [start]) (join (both a b) (both (Rest a m) (Rest b n)))
  have h : Exact (fun u v => fixed stop u v ∨ r u v)
      ((Best.same stop.length).union ((x.seq y).shift 1)) :=
    (literal stop).choice ((item.seq tail (separated left right)).shift [start])
  have more {u v} (pair : fixed stop u v ∨ r u v) :
      both (Branch stop start a (Rest a m)) (Branch stop start b (Rest b n)) u v := by
    rcases pair with ⟨l, k⟩ | ⟨_, _, _, _, ⟨rfl, rfl⟩,
      ⟨_, _, _, _, p, q, rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨.inl l, .inl k⟩
    · exact ⟨.inr ⟨_, _, p.1, q.1, rfl⟩, .inr ⟨_, _, p.2, q.2, rfl⟩⟩
  have both_more {u v} (l : ∃ w t, a w ∧ Rest a m t ∧ start :: (w ++ t) = u)
      (k : ∃ w t, b w ∧ Rest b n t ∧ start :: (w ++ t) = v) : r u v := by
    obtain ⟨_, _, w, t, rfl⟩ := l
    obtain ⟨_, _, w', t', rfl⟩ := k
    exact ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨_, _, _, _, ⟨w, w'⟩, ⟨t, t'⟩, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u v z ⟨rfl | l, k⟩ p q
    · exact p.length_le.trans (le_max_left _ _)
    rcases k with rfl | k
    · exact q.length_le.trans (le_max_left _ _)
    · exact h.upper (.inr (both_more l k)) p q
  · obtain ⟨u, v, z, pair, p, q, size⟩ := h.attained
    exact ⟨u, v, z, more pair, p, q, size⟩
  · rintro u ⟨rfl | l, k⟩
    · exact h.whole (.inl ⟨rfl, rfl⟩)
    rcases k with rfl | k
    · exact h.whole (.inl ⟨rfl, rfl⟩)
    · exact h.whole (.inr (both_more l k))
  · intro i eq
    obtain ⟨u, pair, len⟩ := h.common eq
    exact ⟨u, more pair, len⟩

private theorem only_stop {stop : Bytes} (l : a stop) (r : b stop)
    (one : (∀ x, a x → x = stop) ∨ (∀ y, b y → y = stop)) :
    Exact (both a b) (.same stop.length) := by
  refine Exact.same _ ?_ ⟨stop, ⟨l, r⟩, rfl⟩
  intro u v z pair p q
  rcases one with left | right
  · exact (left _ pair.1) ▸ p.length_le
  · exact (right _ pair.2) ▸ q.length_le

private theorem closing (a : Language) (n : Nat) : Rest a n [93#u8] := by
  cases n with
  | zero => rfl
  | succ => exact .inl rfl

theorem rest_exact (left : Elements a) (right : Elements b) (item : Exact (both a b) x)
    (m n : Nat) : Exact (both (Rest a m) (Rest b n)) (restBest x (min m n)) := by
  induction m generalizing n with
  | zero =>
    rw [Nat.zero_min]
    exact only_stop (closing _ _) (closing _ _) (.inl fun _ e => e)
  | succ m ih =>
    cases n with
    | zero =>
      rw [Nat.min_zero]
      exact only_stop (closing _ _) (closing _ _) (.inr fun _ e => e)
    | succ n =>
      rw [Nat.succ_min_succ, restBest]
      exact branch _ _ left right item (ih n)

/-- info: 'Anna.Lists.rest_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rest_exact

private theorem empty (a : Language) (n : Nat) : ListOf a n [91#u8, 93#u8] := by
  cases n with
  | zero => rfl
  | succ => exact .inl rfl

theorem zero (a b : Language) (h : min m n = 0) :
    Exact (both (ListOf a m) (ListOf b n)) (.same 2) := by
  apply only_stop (empty _ _) (empty _ _)
  rcases (show m = 0 ∨ n = 0 by omega) with rfl | rfl
  · exact .inl fun _ e => e
  · exact .inr fun _ e => e

/-- info: 'Anna.Lists.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero

theorem list_exact (left : Elements a) (right : Elements b) (item : Exact (both a b) x)
    (m n : Nat) : Exact (both (ListOf a m) (ListOf b n)) (listBest x (min m n)) := by
  by_cases h : min m n = 0
  · rw [h]
    exact zero _ _ h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_min_succ, listBest]
  exact branch _ _ left right item (rest_exact left right item i j)

/-- info: 'Anna.Lists.list_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_exact

end Anna.Lists
