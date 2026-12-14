import Minerva.Process.Cubes.JoinsGrid

/-! # Vector systems: reductions that keep every class of maximal runs

## The question

A search that explores, at each vector, only a selected set of threads visits fewer vectors.
Which selections still reach every vector at which no thread can step, so that the reduced search
decides deadlock?

## What the module owns

* `Maximal S r`: `r` is a run after which no thread can step. `Selected S amp r`: each step of `r`
  is by a thread of `amp` at the vector before it. `SelectedReached S amp x`: a selected run ends
  at `x`.
* `Source S A`: every nonempty maximal run has, in its class, a run starting in `A`.
  `Stubborn S A`: after every run of threads outside `A` some thread of `A` can step, and a thread
  of `A` that can step after such a run could step before its last step.
* `selected_of_source`, `source_of_selected`, `source_of_stubborn`, `selected_of_stubborn`,
  `selectedReached_iff_of_dead`, `deadlockFree_iff_selected`, `stubborn_univ`; with at most one
  selected thread everywhere, `selected_prefix_or`, `maximal_flips_of_subsingleton`,
  `dead_unique_of_subsingleton`.

## The answer

A selection that is a source set of the system seen from the end of every selected run keeps every
class of maximal runs (`selected_of_source`); at the origin the condition is necessary
(`source_of_selected`). So the reduced search reaches exactly the reached dead vectors
(`selectedReached_iff_of_dead`), and a property holds at every reached dead vector iff it holds at
those the reduced search reaches (`deadlockFree_iff_selected`). All runs to a vector have its
length, so each dead vector is found at its depth. Stubborn sets are source sets
(`source_of_stubborn`). With at most one selected thread everywhere, the selected runs form a
chain, all maximal runs are in one class, and at most one dead vector is reached
(`dead_unique_of_subsingleton`).

* `selected_of_source`: by induction on the length of a maximal run seen from a selected run, over
  all selected runs. The run flips to one starting with a selected thread; the selected run
  extended by that thread is selected, and the rest is maximal seen from it and shorter.
* `source_of_stubborn`: a maximal run has a letter in `A`, since otherwise a thread of `A` could
  step after it. No step before the first such letter enables it, so it can step after every
  prefix before it and moves to the front one flip at a time (`flips_ladder`).
* `maximal_flips_of_subsingleton`: two maximal runs flip to selected runs, which are comparable as
  prefixes; a maximal run is a prefix of no other run.

## Credits

The closest statements in print: source sets, of Abdulla, Aronis, Jonsson and Sagonas (Journal of
the ACM, 2017; locus not cited), and the source-set condition for deadlock-preserving reduction
in the setting of Herbreteau, Larroze-Jardiné and Walukiewicz (CONCUR 2025, Proposition 3), who
also prove state-optimal reduction hard. Stubborn sets are Valmari's and persistent sets
Godefroid's (named, not cited). In a vector system the commutation clause of stubborn sets is
free: legality reads the vector only, so two steps of different threads commute whenever both
orders are legal. `Stubborn` keeps the clauses for deadlocks.

## Not claimed

* No executable search is verified here.
* No novelty is claimed.
-/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-- A maximal run: no thread can step after it. -/
def Maximal (S : VSys Θ) (r : List Θ) : Prop := IsRun S r ∧ ∀ i, ¬ S.legal (vec (r ++ [i]))

/-- A run of the reduced system: each step is by a thread selected at the vector before it. -/
def Selected (S : VSys Θ) (amp : (Θ → ℕ) → Set Θ) (r : List Θ) : Prop :=
  IsRun S r ∧ ∀ (u : List Θ) (i : Θ), u ++ [i] <+: r → i ∈ amp (vec u)

/-- Reached by a reduced run. -/
def SelectedReached (S : VSys Θ) (amp : (Θ → ℕ) → Set Θ) (x : Θ → ℕ) : Prop :=
  ∃ r, Selected S amp r ∧ vec r = x

/-- A source set at the origin: every nonempty maximal run has, in its class, a run starting
in `A`. -/
def Source (S : VSys Θ) (A : Set Θ) : Prop :=
  ∀ w, w ≠ [] → Maximal S w → ∃ i ∈ A, ∃ w', Flips S w (i :: w')

/-- A stubborn set at the origin, for deadlocks. After every run of threads outside `A` some
thread of `A` can step; a thread of `A` that can step after such a run could step before its
last step. -/
def Stubborn (S : VSys Θ) (A : Set Θ) : Prop :=
  (∀ w, (∀ j ∈ w, j ∉ A) → IsRun S w → ∃ i ∈ A, S.legal (vec (w ++ [i]))) ∧
    ∀ (w : List Θ) (j i : Θ), (∀ k ∈ w, k ∉ A) → j ∉ A → i ∈ A → IsRun S (w ++ [j]) →
      S.legal (vec (w ++ [j, i])) → S.legal (vec (w ++ [i]))

section Helpers

variable {S : VSys Θ} {amp : (Θ → ℕ) → Set Θ}

/-- The vector of `i :: l` is that of `l ++ [i]`. -/
theorem vec_cons_eq_append (i : Θ) (l : List Θ) : vec (i :: l) = vec (l ++ [i]) :=
  vec_perm (List.perm_append_singleton i l).symm

/-- A selected run extended by a legal step selected at its end. -/
theorem selected_append_singleton {z : List Θ} {i : Θ} (hz : Selected S amp z)
    (hi : i ∈ amp (vec z)) (hl : S.legal (vec (z ++ [i]))) : Selected S amp (z ++ [i]) := by
  refine ⟨isRun_append_singleton.mpr ⟨hz.1, hl⟩, fun u k hu => ?_⟩
  rcases List.prefix_concat_iff.mp hu with h | h
  · obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h2
    exact h2 ▸ hi
  · exact hz.2 u k h

/-- The empty word is selected below any run. -/
theorem selected_nil {r : List Θ} (hr : IsRun S r) : Selected S amp [] :=
  ⟨fun u hu => by
    rw [(List.mem_inits u []).mp hu |> List.prefix_nil.mp]
    exact isRun_legal (isRun_of_prefix hr (List.nil_prefix)),
    fun u i hu => by simp [List.prefix_nil] at hu⟩

/-- Flips keep maximal runs. -/
theorem maximal_of_flips {w w' : List Θ} (hw : Maximal S w) (hf : Flips S w w') :
    Maximal S w' :=
  ⟨flips_isRun hw.1 hf, fun i => by
    rw [vec_append, ← flips_vec hf, ← vec_append]
    exact hw.2 i⟩

/-- The tail of a maximal run is maximal seen from its first step. -/
theorem maximal_shift_cons {i : Θ} {w : List Θ} (h : Maximal S (i :: w)) :
    Maximal (S.shift (vec [i])) w :=
  ⟨isRun_shift_of_cons h.1, fun k hk => h.2 k (by rw [List.cons_append, vec_cons]; exact hk)⟩

/-- `selected_of_source`, seen from any reduced run, by induction on the length. -/
theorem selected_of_source_aux
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z))) :
    ∀ (n : ℕ) (z w : List Θ), w.length = n → Selected S amp z →
      Maximal (S.shift (vec z)) w →
        ∃ w', Flips (S.shift (vec z)) w w' ∧ Selected S amp (z ++ w') := by
  intro n
  induction n with
  | zero =>
    intro z w hn hz _
    rw [List.length_eq_zero_iff] at hn
    subst hn
    exact ⟨[], ReflTransGen.refl, by simpa using hz⟩
  | succ n ih =>
    intro z w hn hz hw
    have hne : w ≠ [] := by rintro rfl; simp at hn
    obtain ⟨i, hi, w1, hf⟩ := h z hz w hne hw
    have hm := maximal_of_flips hw hf
    have hi1 : IsRun (S.shift (vec z)) [i] := isRun_of_prefix hm.1 ⟨w1, rfl⟩
    have hzi : Selected S amp (z ++ [i]) :=
      selected_append_singleton hz hi (by rw [vec_append]; exact isRun_legal hi1)
    have hm1 : Maximal (S.shift (vec (z ++ [i]))) w1 := by
      rw [vec_append, ← shift_shift]
      exact maximal_shift_cons hm
    have hlen : w1.length = n := by
      have := Grid.flips_length hf
      simp only [List.length_cons] at this
      omega
    obtain ⟨w1', hf1, hs⟩ := ih (z ++ [i]) w1 hlen hzi hm1
    refine ⟨i :: w1', hf.trans ?_, by simpa using hs⟩
    have hf1' : Flips ((S.shift (vec z)).shift (vec [i])) w1 w1' := by
      rw [shift_shift, ← vec_append]
      exact hf1
    simpa using flips_append_left hi1 hf1'

omit [DecidableEq Θ] in
/-- The first letter of a word in `A`. -/
theorem exists_first_mem {A : Set Θ} : ∀ {w : List Θ}, (∃ j ∈ w, j ∈ A) →
    ∃ p i t, w = p ++ i :: t ∧ i ∈ A ∧ ∀ k ∈ p, k ∉ A
  | [], ⟨_, hj, _⟩ => by simp at hj
  | a :: w, ⟨j, hj, hjA⟩ => by
    by_cases ha : a ∈ A
    · exact ⟨[], a, w, rfl, ha, by simp⟩
    · have hw : ∃ j ∈ w, j ∈ A := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hjA ha
        · exact ⟨j, hj, hjA⟩
      obtain ⟨p, i, t, rfl, hi, hp⟩ := exists_first_mem hw
      exact ⟨a :: p, i, t, rfl, hi, List.forall_mem_cons.mpr ⟨ha, hp⟩⟩

/-- In a stubborn set, the first letter `i` in `A` of a run `p ++ i :: t` can step after every
prefix of `p`. -/
theorem legal_prefix_of_stubborn {A : Set Θ} (h : Stubborn S A) {p t : List Θ} {i : Θ}
    (hw : IsRun S (p ++ i :: t)) (hi : i ∈ A) (hp : ∀ k ∈ p, k ∉ A) :
    ∀ q p', p' ++ q = p → S.legal (vec (p' ++ [i])) := by
  intro q
  induction q with
  | nil =>
    intro p' e
    rw [List.append_nil] at e
    subst e
    exact isRun_legal (isRun_of_prefix hw (by simp))
  | cons j q ih =>
    intro p' e
    subst e
    have h1 := ih (p' ++ [j]) (by simp)
    refine h.2 p' j i (fun k hk => hp k (by simp [hk])) (hp j (by simp)) hi
      (isRun_of_prefix hw (by simp)) (by simpa using h1)

/-- `selected_prefix_or` after a common prefix `z`. -/
theorem selected_prefix_or_aux (hs : ∀ x, (amp x).Subsingleton) :
    ∀ (r z r' : List Θ), Selected S amp (z ++ r) → Selected S amp (z ++ r') →
      r <+: r' ∨ r' <+: r
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, _, [], _, _ => Or.inr List.nil_prefix
  | a :: r, z, b :: r', h, h' => by
    have ha : a ∈ amp (vec z) := h.2 z a (by simp)
    have hb : b ∈ amp (vec z) := h'.2 z b (by simp)
    obtain rfl := hs (vec z) ha hb
    rcases selected_prefix_or_aux hs r (z ++ [a]) r' (by simpa using h) (by simpa using h') with
      hp | hp
    · exact Or.inl ((List.prefix_cons_inj a).mpr hp)
    · exact Or.inr ((List.prefix_cons_inj a).mpr hp)

/-- A maximal run is a prefix of a run only of itself. -/
theorem eq_of_maximal_prefix {q q' : List Θ} (hq : Maximal S q) (hq' : IsRun S q')
    (h : q <+: q') : q = q' := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp
  | cons k t => exact absurd (isRun_legal (isRun_of_prefix hq' (by simp))) (hq.2 k)

end Helpers

variable (S : VSys Θ) (amp : (Θ → ℕ) → Set Θ)

/-- Source sets after every reduced run: every maximal run is flip-equivalent to a reduced
run. -/
theorem selected_of_source
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z))) :
    ∀ r, Maximal S r → ∃ r', Flips S r r' ∧ Selected S amp r' := by
  intro r hr
  have := selected_of_source_aux h r.length [] r rfl (selected_nil hr.1) (by rwa [shift_nil])
  rw [shift_nil] at this
  simpa using this

/-- The converse at the origin: a reduction that keeps every class of maximal runs selects a
source set at the origin. -/
theorem source_of_selected
    (h : ∀ r, Maximal S r → ∃ r', Flips S r r' ∧ Selected S amp r') :
    Source S (amp (vec [])) := by
  intro w hne hw
  obtain ⟨r', hf, hs⟩ := h w hw
  cases r' with
  | nil => exact absurd (List.length_eq_zero_iff.mp (by simpa using Grid.flips_length hf)) hne
  | cons i w' => exact ⟨i, hs.2 [] i ⟨w', rfl⟩, w', hf⟩

/-- Stubborn sets are source sets. -/
theorem source_of_stubborn {A : Set Θ} (h : Stubborn S A) : Source S A := by
  intro w _ hw
  by_cases hA : ∃ j ∈ w, j ∈ A
  swap
  · push Not at hA
    obtain ⟨i, _, hi⟩ := h.1 w hA hw.1
    exact absurd hi (hw.2 i)
  obtain ⟨p, i, t, rfl, hi, hp⟩ := exists_first_mem hA
  have hw1 := hw.1
  have key := legal_prefix_of_stubborn h hw1 hi hp
  have hrun : ∀ p', p' <+: p → IsRun S (i :: p') := by
    intro p'
    induction p' using List.reverseRecOn with
    | nil =>
      intro hpre
      refine isRun_append_singleton (u := []).mpr ⟨isRun_of_prefix hw1 List.nil_prefix, ?_⟩
      simpa using key p [] (by simp)
    | append_singleton p' j ih =>
      intro ⟨q, e⟩
      rw [← List.cons_append]
      refine isRun_append_singleton.mpr ⟨ih ⟨j :: q, by simpa using e⟩, ?_⟩
      rw [List.cons_append, vec_cons_eq_append]
      exact key q (p' ++ [j]) e
  have hrun' : IsRun S (i :: (p ++ t)) := by
    rw [← List.cons_append]
    refine isRun_append_iff.mpr ⟨hrun p (List.prefix_refl p), ?_⟩
    rw [vec_cons_eq_append]
    exact (isRun_append_iff.mp (by simpa using hw1)).2
  exact ⟨i, hi, p ++ t, flips_ladder (fun hm => hp i hm hi) hw1 hrun'⟩

/-- Stubborn sets after every reduced run that can be extended. -/
theorem selected_of_stubborn
    (h : ∀ z, Selected S amp z → (∃ i, S.legal (vec (z ++ [i]))) →
      Stubborn (S.shift (vec z)) (amp (vec z))) :
    ∀ r, Maximal S r → ∃ r', Flips S r r' ∧ Selected S amp r' := by
  refine selected_of_source S amp fun z hz => ?_
  by_cases he : ∃ i, S.legal (vec (z ++ [i]))
  · exact source_of_stubborn _ (h z hz he)
  · intro w hne hw
    obtain ⟨i, w', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine absurd ⟨i, ?_⟩ he
    rw [vec_append]
    exact isRun_legal (isRun_of_prefix hw.1 ⟨w', rfl⟩)

/-- The reduced search reaches exactly the dead vectors that are reached. -/
theorem selectedReached_iff_of_dead
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (x : Θ → ℕ) (hd : ∀ i, ¬ S.legal (x + vec [i])) :
    SelectedReached S amp x ↔ Reached S x := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr.1, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', hf, hs⟩ := selected_of_source S amp h r
      ⟨hr, fun i => by rw [vec_append]; exact hd i⟩
    exact ⟨r', hs, (flips_vec hf).symm⟩

/-- Deadlock freedom is decided by the reduced search: `fin` holds at every reached dead vector
if it holds at those reached by reduced runs. -/
theorem deadlockFree_iff_selected
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (fin : (Θ → ℕ) → Prop) :
    (∀ x, Reached S x → (∀ i, ¬ S.legal (x + vec [i])) → fin x) ↔
      ∀ x, SelectedReached S amp x → (∀ i, ¬ S.legal (x + vec [i])) → fin x :=
  ⟨fun H x hx hd => H x ((selectedReached_iff_of_dead S amp h x hd).mp hx) hd,
    fun H x hx hd => H x ((selectedReached_iff_of_dead S amp h x hd).mpr hx) hd⟩

/-- Selecting every thread is a reduction. -/
theorem stubborn_univ (hx : ∃ i, S.legal (vec [i])) : Stubborn S Set.univ := by
  refine ⟨fun w hw _ => ?_, fun _ j _ _ hj _ _ _ => absurd (Set.mem_univ j) hj⟩
  cases w with
  | nil =>
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, Set.mem_univ i, hi⟩
  | cons j w => exact absurd (Set.mem_univ j) (hw j (by simp))

/-! ## One selected thread everywhere -/

/-- With at most one selected thread everywhere, selected runs are comparable as prefixes. -/
theorem selected_prefix_or (hs : ∀ x, (amp x).Subsingleton) {r r' : List Θ}
    (h : Selected S amp r) (h' : Selected S amp r') : r <+: r' ∨ r' <+: r :=
  selected_prefix_or_aux hs r [] r' (by simpa using h) (by simpa using h')

/-- Source sets with at most one thread after every reduced run: all maximal runs are in one
class. -/
theorem maximal_flips_of_subsingleton
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (hs : ∀ x, (amp x).Subsingleton) {r r' : List Θ} (hr : Maximal S r) (hr' : Maximal S r') :
    Flips S r r' := by
  obtain ⟨q, hf, hq⟩ := selected_of_source S amp h r hr
  obtain ⟨q', hf', hq'⟩ := selected_of_source S amp h r' hr'
  have hm := maximal_of_flips hr hf
  have hm' := maximal_of_flips hr' hf'
  have e : q = q' := by
    rcases selected_prefix_or S amp hs hq hq' with hp | hp
    · exact eq_of_maximal_prefix hm hm'.1 hp
    · exact (eq_of_maximal_prefix hm' hm.1 hp).symm
  subst e
  exact hf.trans (flips_symm hf')

/-- The same, on vectors: there is at most one reached dead vector. -/
theorem dead_unique_of_subsingleton
    (h : ∀ z, Selected S amp z → Source (S.shift (vec z)) (amp (vec z)))
    (hs : ∀ x, (amp x).Subsingleton) {x y : Θ → ℕ} (hx : Reached S x) (hy : Reached S y)
    (dx : ∀ i, ¬ S.legal (x + vec [i])) (dy : ∀ i, ¬ S.legal (y + vec [i])) : x = y := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨r', hr', rfl⟩ := hy
  exact flips_vec (maximal_flips_of_subsingleton S amp h hs
    ⟨hr, fun i => by rw [vec_append]; exact dx i⟩ ⟨hr', fun i => by rw [vec_append]; exact dy i⟩)

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.vec_cons_eq_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_cons_eq_append

/-- info: 'Minerva.Process.Cubes.selected_append_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_append_singleton

/-- info: 'Minerva.Process.Cubes.selected_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_nil

/-- info: 'Minerva.Process.Cubes.maximal_of_flips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.maximal_of_flips

/-- info: 'Minerva.Process.Cubes.maximal_shift_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.maximal_shift_cons

/-- info: 'Minerva.Process.Cubes.selected_of_source_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_of_source_aux

/-- info: 'Minerva.Process.Cubes.exists_first_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_first_mem

/-- info: 'Minerva.Process.Cubes.legal_prefix_of_stubborn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_prefix_of_stubborn

/-- info: 'Minerva.Process.Cubes.selected_prefix_or_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_prefix_or_aux

/-- info: 'Minerva.Process.Cubes.eq_of_maximal_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eq_of_maximal_prefix

/-- info: 'Minerva.Process.Cubes.selected_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_of_source

/-- info: 'Minerva.Process.Cubes.source_of_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.source_of_selected

/-- info: 'Minerva.Process.Cubes.source_of_stubborn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.source_of_stubborn

/-- info: 'Minerva.Process.Cubes.selected_of_stubborn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_of_stubborn

/-- info: 'Minerva.Process.Cubes.selectedReached_iff_of_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selectedReached_iff_of_dead

/-- info: 'Minerva.Process.Cubes.deadlockFree_iff_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.deadlockFree_iff_selected

/-- info: 'Minerva.Process.Cubes.stubborn_univ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.stubborn_univ

/-- info: 'Minerva.Process.Cubes.selected_prefix_or' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.selected_prefix_or

/-- info: 'Minerva.Process.Cubes.maximal_flips_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.maximal_flips_of_subsingleton

/-- info: 'Minerva.Process.Cubes.dead_unique_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.dead_unique_of_subsingleton
