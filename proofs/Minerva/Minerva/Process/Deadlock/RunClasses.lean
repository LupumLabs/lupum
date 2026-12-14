import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Runs up to exchange in a system with pairwise conflicts

## The question

Threads advance one step at a time, and a vector of positions is legal iff every pair of
positions is open. Two runs to the same vector are equivalent if one becomes the other by
exchanging adjacent steps of different threads through legal vectors. How does one tell whether
two runs are equivalent without searching for the exchanges?

## What the module owns

* `Sys`: for each pair of threads, the open pairs of positions.
* `vec`, `Legal`, `IsRun`: the vector of a word of thread names, legal vectors, and words all of
  whose prefixes have legal vectors.
* `Flip`: exchange of two adjacent steps of different threads, both words runs.
* `First r i j p q`: the run takes thread `i` beyond `p` while thread `j` is still below `q`;
  for a closed pair `(i at p, j at q)` this says on which side the run passes it.
* `SameSides`: two runs pass every closed pair on the same side.
* `sameSides_of_flip`, `flips_of_sameSides`, `flips_iff_sameSides`: runs with the same steps are
  joined by flips iff they pass every closed pair on the same side.
* `isRun_iff`, `first_iff`, `vec_perm`, `prefix_append_iff`, `sameSides_trans`, `isRun_swap`:
  helpers, public for `RunCount`.

## Non-claims

Nothing about counting the classes or about least runs. The side form `flips_iff_sameSides` is
ours and holds for pairwise conflicts only: it fails for some stably concurrent systems whose
legality is not pairwise. A semaphore of capacity two breaks both forms; nothing is claimed for
it. The linear-extension form below is cited, not proved. Instances (`Exclusion.Maze`, lock
programs on positions) are not in this module.

## Citations

The linear-extension form (a class of runs is the set of linear extensions of its dependence
order) holds for every stably concurrent automaton: F. Bracho, M. Droste and D. Kuske,
Theoretical Computer Science 174 (1997), Corollary 4.9; M. Droste and D. Kuske, CSL 1995,
LNCS 1092, Theorem 6. A system with pairwise conflicts is stably concurrent, since each pair
projection of the missing corner of a cube is witnessed at a legal corner (hand argument, RQ628a
intake of 16 November 2026, which also holds the finite check of the failure above). Hand
argument for the side form: RQ623a intake of 15 November 2026, section 4, I1. It is the discrete
form of M. Raussen, Simplicial models of trace spaces II, Aalborg R-2010-14, Propositions 5.5
and 5.6, at an arbitrary target. Both intakes are research notes outside the repository.
-/

namespace Minerva.Process.Deadlock.RunClasses

variable {Θ : Type*} [DecidableEq Θ]

/-- A system with pairwise conflicts: `ok i j p q` says that thread `i` at position `p` and
thread `j` at position `q` may stand together. -/
structure Sys (Θ : Type*) where
  /-- The open pairs. -/
  ok : Θ → Θ → ℕ → ℕ → Prop
  /-- Openness is one relation on the pair. -/
  symm : ∀ i j p q, ok i j p q → ok j i q p

/-- The vector of a word of thread names: how often each thread has stepped. -/
def vec (r : List Θ) : Θ → ℕ := fun i => r.count i

/-- Every pair of positions of distinct threads is open. -/
def Legal (S : Sys Θ) (x : Θ → ℕ) : Prop :=
  ∀ i j, i ≠ j → S.ok i j (x i) (x j)

/-- A run: every prefix has a legal vector. -/
def IsRun (S : Sys Θ) (r : List Θ) : Prop :=
  ∀ u ∈ r.inits, Legal S (vec u)

/-- Exchange of two adjacent steps of different threads; both words are runs. -/
inductive Flip (S : Sys Θ) : List Θ → List Θ → Prop
  | mk (u w : List Θ) (i j : Θ) : i ≠ j → IsRun S (u ++ i :: j :: w) →
      IsRun S (u ++ j :: i :: w) → Flip S (u ++ i :: j :: w) (u ++ j :: i :: w)

/-- The word takes thread `i` beyond `p` while thread `j` is still below `q`. -/
def First (r : List Θ) (i j : Θ) (p q : ℕ) : Prop :=
  ∃ u ∈ r.inits, p < u.count i ∧ u.count j < q

/-- The two words pass every closed pair on the same side. -/
def SameSides (S : Sys Θ) (r r' : List Θ) : Prop :=
  ∀ i j p q, i ≠ j → ¬S.ok i j p q → (First r i j p q ↔ First r' i j p q)

variable {S : Sys Θ} {r r' : List Θ}

theorem flip_symm (h : Flip S r r') : Flip S r' r := by
  obtain ⟨u, w, i, j, hij, h1, h2⟩ := h
  exact Flip.mk u w j i hij.symm h2 h1

theorem flip_perm (h : Flip S r r') : r.Perm r' := by
  obtain ⟨u, w, i, j, -, -, -⟩ := h
  exact List.Perm.append_left u (List.Perm.swap j i w)

/-! Prefixes. -/

/-- A run: every prefix has a legal vector. -/
theorem isRun_iff : IsRun S r ↔ ∀ z, z <+: r → Legal S (vec z) := by
  simp only [IsRun, List.mem_inits]

/-- `First` through prefixes. -/
theorem first_iff {i j : Θ} {p q : ℕ} :
    First r i j p q ↔ ∃ z, z <+: r ∧ p < z.count i ∧ z.count j < q := by
  simp only [First, List.mem_inits]

/-- Words with the same steps have the same vector. -/
theorem vec_perm {l l' : List Θ} (h : l.Perm l') : vec l = vec l' :=
  funext fun i => h.count_eq i

/-- The prefixes of `u ++ l`. -/
theorem prefix_append_iff {α : Type*} {z u l : List α} :
    z <+: u ++ l ↔ z <+: u ∨ ∃ l₁, l₁ <+: l ∧ z = u ++ l₁ := by
  constructor
  · intro h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append u l) with h1 | ⟨l₁, rfl⟩
    · exact Or.inl h1
    · exact Or.inr ⟨l₁, (List.prefix_append_right_inj u).mp h, rfl⟩
  · rintro (h | ⟨l₁, h, rfl⟩)
    · exact h.trans (List.prefix_append u l)
    · exact (List.prefix_append_right_inj u).mpr h

/-- The prefixes of `u ++ i :: j :: w`. -/
private theorem prefix_flip {α : Type*} {u w z : List α} {i j : α}
    (h : z <+: u ++ i :: j :: w) :
    z <+: u ∨ z = u ++ [i] ∨ ∃ w₁, w₁ <+: w ∧ z = u ++ i :: j :: w₁ := by
  rcases prefix_append_iff.mp h with h | ⟨l₁, hl, rfl⟩
  · exact Or.inl h
  · rcases List.prefix_cons_iff.mp hl with rfl | ⟨t, rfl, ht⟩
    · exact Or.inl (by simp)
    · rcases List.prefix_cons_iff.mp ht with rfl | ⟨t', rfl, ht'⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨t', ht', rfl⟩)

/-- One side of a closed pair survives a flip. -/
private theorem first_of_flip (h : Flip S r r') {a b : Θ} {p q : ℕ} (hab : a ≠ b)
    (hok : ¬S.ok a b p q) (hf : First r a b p q) : First r' a b p q := by
  obtain ⟨u, w, i, j, hij, -, h2⟩ := h
  rw [isRun_iff] at h2
  rw [first_iff] at hf ⊢
  obtain ⟨z, hz, hp, hq⟩ := hf
  rcases prefix_flip hz with hz | rfl | ⟨w₁, hw, rfl⟩
  · exact ⟨z, hz.trans (List.prefix_append _ _), hp, hq⟩
  · by_cases h1 : p < u.count a
    · refine ⟨u, List.prefix_append _ _, h1, ?_⟩
      have := (List.prefix_append u [i]).count_le b
      omega
    have hia : i = a := by
      by_contra hia
      simp [hia] at hp
      omega
    subst hia
    have hpu : u.count i = p := by simp at hp; omega
    by_cases h3 : (u ++ [j, i]).count b < q
    · refine ⟨u ++ [j, i], ⟨w, by simp⟩, ?_, h3⟩
      rw [List.count_append, List.count_cons_of_ne (Ne.symm hij), List.count_singleton_self]
      omega
    have hjb : j = b := by
      by_contra hjb
      simp [hjb, hab] at h3 hq
      omega
    subst hjb
    have hqu : u.count j + 1 = q := by simp [hab] at h3 hq; omega
    have := h2 (u ++ [j]) ⟨i :: w, by simp⟩ i j hij
    simp only [vec, List.count_append, List.count_singleton_self, List.count_singleton,
      beq_iff_eq, Ne.symm hij, if_false] at this
    rw [hpu, Nat.add_zero, hqu] at this
    exact (hok this).elim
  · refine ⟨u ++ j :: i :: w₁, by simpa using hw, ?_⟩
    have e := (List.perm_append_left_iff u).mpr (List.Perm.swap j i w₁)
    rw [← e.count_eq, ← e.count_eq]
    exact ⟨hp, hq⟩

/-- A flip keeps every side: the corner it adds is legal. -/
theorem sameSides_of_flip (h : Flip S r r') : SameSides S r r' := by
  exact fun _ _ _ _ hab hok =>
    ⟨first_of_flip h hab hok, first_of_flip (flip_symm h) hab hok⟩

/-! Bubbling a step to the front. -/

private theorem sameSides_symm (h : SameSides S r r') : SameSides S r' r :=
  fun i j p q hij hok => (h i j p q hij hok).symm

/-- Same sides is transitive. -/
theorem sameSides_trans {r₁ r₂ r₃ : List Θ} (h₁ : SameSides S r₁ r₂)
    (h₂ : SameSides S r₂ r₃) : SameSides S r₁ r₃ :=
  fun i j p q hij hok => (h₁ i j p q hij hok).trans (h₂ i j p q hij hok)

/-- The last prefix below a level, entered from below. -/
private theorem exists_last_below {k : Θ} {Q : ℕ} {y₀ r : List Θ} (h : y₀ <+: r)
    (h₀ : y₀.count k < Q) (h₁ : Q ≤ r.count k) :
    ∃ y, y₀ <+: y ∧ y ++ [k] <+: r ∧ y.count k + 1 = Q := by
  obtain ⟨z, rfl⟩ := h
  induction z generalizing y₀ with
  | nil => simp at h₁; omega
  | cons b z ih =>
    by_cases hb : b = k ∧ y₀.count k + 1 = Q
    · obtain ⟨rfl, hQ⟩ := hb
      exact ⟨y₀, List.prefix_refl _, ⟨z, by simp⟩, hQ⟩
    · have h₀' : (y₀ ++ [b]).count k < Q := by
        by_cases hbk : b = k
        · subst hbk
          simp at hb ⊢
          omega
        · simp [hbk]
          omega
      obtain ⟨y, hy, hyr, hyQ⟩ := ih h₀' (by simpa using h₁)
      exact ⟨y, (List.prefix_append y₀ [b]).trans hy, by simpa using hyr, hyQ⟩

private theorem split_first {a : Θ} {l : List Θ} (h : a ∈ l) :
    ∃ v w, l = v ++ a :: w ∧ a ∉ v := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = a
    · exact ⟨[], l, by simp [hb], by simp⟩
    · obtain ⟨v, w, rfl, hv⟩ := ih (by simpa [Ne.symm hb] using h)
      exact ⟨b :: v, w, rfl, by simp [Ne.symm hb, hv]⟩

/-- An exchange whose one new vector is legal keeps a run. -/
theorem isRun_swap {U w : List Θ} {a c : Θ} (h : IsRun S (U ++ c :: a :: w))
    (hl : Legal S (vec (U ++ [a]))) : IsRun S (U ++ a :: c :: w) := by
  rw [isRun_iff] at h ⊢
  intro z hz
  rcases prefix_flip hz with hz | rfl | ⟨w₁, hw, rfl⟩
  · exact h z (hz.trans (List.prefix_append _ _))
  · exact hl
  · rw [vec_perm ((List.perm_append_left_iff U).mpr (List.Perm.swap c a w₁))]
    exact h _ (by simpa using hw)

private theorem count_snoc_self {l : List Θ} {a : Θ} : (l ++ [a]).count a = l.count a + 1 := by
  simp

private theorem count_snoc_ne {l : List Θ} {a b : Θ} (h : b ≠ a) :
    (l ++ [b]).count a = l.count a := by
  simp [h]

/-- The corner of the exchange is legal. -/
private theorem corner_legal {u t v₀ w : List Θ} {a c : Θ}
    (hr : IsRun S (u ++ a :: t)) (hr' : IsRun S (u ++ v₀ ++ c :: a :: w))
    (hav : a ∉ v₀) (hca : c ≠ a) (hp : (u ++ a :: t).Perm (u ++ v₀ ++ c :: a :: w))
    (hs : SameSides S (u ++ a :: t) (u ++ v₀ ++ c :: a :: w)) :
    Legal S (vec (u ++ v₀ ++ [a])) := by
  rw [isRun_iff] at hr hr'
  have hU : Legal S (vec (u ++ v₀)) := hr' _ (List.prefix_append _ _)
  have hUa : (u ++ v₀).count a = u.count a := by
    simp [List.count_eq_zero_of_not_mem hav]
  have key : ∀ k, k ≠ a → S.ok a k (u.count a + 1) ((u ++ v₀).count k) := by
    intro k hka
    by_contra hk
    by_cases hck : c = k
    · subst hck
      -- `r` stands below the corner after its step of `a`
      have hlt : u.count c < (u ++ v₀).count c := by
        rcases Nat.lt_or_eq_of_le ((List.prefix_append u v₀).count_le c) with h1 | h1
        · exact h1
        · have := hr (u ++ [a]) ⟨t, by simp⟩ a c (Ne.symm hca)
          simp only [vec] at this
          rw [count_snoc_self, count_snoc_ne (Ne.symm hca), h1] at this
          exact absurd this hk
      have htop : (u ++ v₀).count c + 1 ≤ (u ++ a :: t).count c := by
        rw [hp.count_eq]
        simp
        omega
      -- the step of `c` that reaches the corner level on `r`
      obtain ⟨y, hy, hyr, hyQ⟩ := exists_last_below (k := c) (Q := (u ++ v₀).count c)
        (y₀ := u ++ [a]) (r := u ++ a :: t) ⟨t, by simp⟩
        (by rw [count_snoc_ne (Ne.symm hca)]; exact hlt) (by omega)
      have hya : u.count a + 1 ≤ y.count a := by
        have := hy.count_le a
        rwa [count_snoc_self] at this
      have hly := hr _ hyr a c (Ne.symm hca)
      simp only [vec] at hly
      rw [count_snoc_ne hca, count_snoc_self, hyQ] at hly
      have hlt' : u.count a + 1 < y.count a := by
        rcases Nat.lt_or_eq_of_le hya with h1 | h1
        · exact h1
        · rw [← h1] at hly
          exact absurd hly hk
      -- so `r` passes `a` first, and `r'` does not
      have hf : First (u ++ a :: t) a c (u.count a + 1) ((u ++ v₀).count c) :=
        first_iff.mpr ⟨y, (List.prefix_append y [c]).trans hyr, hlt', by omega⟩
      obtain ⟨z, hz, hza, hzc⟩ :=
        first_iff.mp ((hs a c _ _ (Ne.symm hca) hk).mp hf)
      have hpre : u ++ v₀ ++ [c] <+: u ++ v₀ ++ c :: a :: w := ⟨a :: w, by simp⟩
      rcases List.prefix_or_prefix_of_prefix hz hpre with h1 | h1
      · have := h1.count_le a
        rw [count_snoc_ne hca, hUa] at this
        omega
      · have := h1.count_le c
        rw [count_snoc_self] at this
        omega
    · -- `r'` itself stands at the corner after `c` and `a`
      have := hr' (u ++ v₀ ++ [c] ++ [a]) ⟨w, by simp⟩ a k (Ne.symm hka)
      simp only [vec] at this
      rw [count_snoc_self, count_snoc_ne hca, count_snoc_ne (Ne.symm hka), count_snoc_ne hck,
        hUa] at this
      exact hk this
  intro i j hij
  by_cases hia : i = a
  · rw [hia] at hij ⊢
    show S.ok a j ((u ++ v₀ ++ [a]).count a) ((u ++ v₀ ++ [a]).count j)
    rw [count_snoc_self, count_snoc_ne hij, hUa]
    exact key j (Ne.symm hij)
  by_cases hja : j = a
  · rw [hja] at hij ⊢
    show S.ok i a ((u ++ v₀ ++ [a]).count i) ((u ++ v₀ ++ [a]).count a)
    rw [count_snoc_self, count_snoc_ne (Ne.symm hij), hUa]
    exact S.symm _ _ _ _ (key i hij)
  show S.ok i j ((u ++ v₀ ++ [a]).count i) ((u ++ v₀ ++ [a]).count j)
  rw [count_snoc_ne (Ne.symm hia), count_snoc_ne (Ne.symm hja)]
  exact hU i j hij

/-- Runs from a common prefix with the same remaining steps and the same sides are joined. -/
private theorem flips_of_sameSides_from (s : List Θ) :
    ∀ u s', IsRun S (u ++ s) → IsRun S (u ++ s') → s.Perm s' →
      SameSides S (u ++ s) (u ++ s') → Relation.ReflTransGen (Flip S) (u ++ s) (u ++ s') := by
  induction s with
  | nil =>
    intro u s' _ _ hp _
    rw [List.nil_perm.mp hp]
  | cons a t ih =>
    intro u s' hr hr' hp hs
    obtain ⟨v, w, rfl, hav⟩ := split_first (hp.mem_iff.mp List.mem_cons_self)
    have ht : t.Perm (v ++ w) := (hp.trans List.perm_middle).cons_inv
    clear hp
    simp only [← List.append_assoc] at hr' hs ⊢
    induction v using List.reverseRecOn generalizing w with
    | nil =>
      simp only [List.append_nil] at hr' hs ⊢
      have := ih (u ++ [a]) w (by simpa using hr) (by simpa using hr') (by simpa using ht)
        (by simpa using hs)
      simpa using this
    | append_singleton v₀ c ihv =>
      have hca : c ≠ a := fun h => hav (by simp [h])
      have hav₀ : a ∉ v₀ := fun h => hav (by simp [h])
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hr' hs ht
      rw [← List.append_assoc] at hr' hs
      have hp : (u ++ a :: t).Perm (u ++ v₀ ++ c :: a :: w) := by
        rw [List.append_assoc]
        refine (List.perm_append_left_iff u).mpr ?_
        exact (ht.cons a).trans
          (by simpa using (List.perm_middle (l₁ := v₀ ++ [c]) (a := a)).symm)
      have hl := corner_legal hr hr' hav₀ hca hp hs
      have hr'' := isRun_swap hr' hl
      have hfl : Flip S (u ++ v₀ ++ a :: c :: w) (u ++ v₀ ++ c :: a :: w) :=
        Flip.mk _ w a c (Ne.symm hca) hr'' hr'
      have hs'' := sameSides_trans hs (sameSides_symm (sameSides_of_flip hfl))
      have := ihv (c :: w) hav₀ (by simpa using ht) (by simpa using hr'') (by simpa using hs'')
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      simp only [List.append_assoc] at this
      exact this.tail (by simpa using hfl)

/-- Runs with the same steps that pass every closed pair on the same side are joined by
flips. -/
theorem flips_of_sameSides (hr : IsRun S r) (hr' : IsRun S r') (hp : r.Perm r')
    (hs : SameSides S r r') : Relation.ReflTransGen (Flip S) r r' := by
  exact flips_of_sameSides_from r [] r' hr hr' hp hs

/-- Runs with the same steps are joined by flips iff they pass every closed pair on the same
side. -/
theorem flips_iff_sameSides (hr : IsRun S r) (hr' : IsRun S r') (hp : r.Perm r') :
    Relation.ReflTransGen (Flip S) r r' ↔ SameSides S r r' := by
  refine ⟨fun h => ?_, flips_of_sameSides hr hr' hp⟩
  clear hr hr' hp
  induction h with
  | refl => exact fun _ _ _ _ _ _ => Iff.rfl
  | tail _ hf ih => exact sameSides_trans ih (sameSides_of_flip hf)

end Minerva.Process.Deadlock.RunClasses

/-- info: 'Minerva.Process.Deadlock.RunClasses.flip_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flip_symm

/-- info: 'Minerva.Process.Deadlock.RunClasses.flip_perm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flip_perm

/-- info: 'Minerva.Process.Deadlock.RunClasses.sameSides_of_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.sameSides_of_flip

/-- info: 'Minerva.Process.Deadlock.RunClasses.flips_of_sameSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flips_of_sameSides

/-- info: 'Minerva.Process.Deadlock.RunClasses.flips_iff_sameSides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.flips_iff_sameSides

/-- info: 'Minerva.Process.Deadlock.RunClasses.isRun_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.isRun_iff

/-- info: 'Minerva.Process.Deadlock.RunClasses.first_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.first_iff

/-- info: 'Minerva.Process.Deadlock.RunClasses.vec_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.vec_perm

/-- info: 'Minerva.Process.Deadlock.RunClasses.prefix_append_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.prefix_append_iff

/-- info: 'Minerva.Process.Deadlock.RunClasses.sameSides_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.sameSides_trans

/-- info: 'Minerva.Process.Deadlock.RunClasses.isRun_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.RunClasses.isRun_swap
