import Minerva.Process.Deadlock.Clock.Realize

/-!
# Product mazes are lock programs, also for stuck states

## The question

`Realize` shows that the lock words of a product maze reach the block boundaries of exactly the
vectors the maze reaches. A thread can also stop inside a block, holding some of the products of
its new value and waiting for another. Such a wait can close a cycle that the maze does not have:
two threads that enter the same two products in opposite orders. When do the lock words reach a
stuck state exactly when the maze reaches a dead end?

## What the module owns

* `PMaze.Disc`: the ordering discipline. A block acquires the entered products in increasing
  index. If thread `x` enters `c` and `c'` in one step, and the partner at some value holds `c'`
  and enters `c` with its next step, both pairs allowed, then `c'` has the smaller index.
* `PMaze.stuck_iff_deadEnd`: under the discipline, the lock program reaches a stuck state iff
  the maze reaches a dead end.

## Non-claims

Without the discipline the left to right direction fails (two threads, products
`{2, 4} × {2}` and `{1, 3} × {2}`, in either order; Q482 note, section 2). The discipline is a
condition on the cover and its numbering, not only on the order: there both numberings break it.
Right to left needs no discipline, but is not stated separately. Interval sides numbered by
increasing lower end of the partner's side satisfy the discipline; that is not proved here.

## Proof

Hand proof: the Q482 note on bounded holding depth (15 November 2026, a research note outside
the repository), Theorem R (a).

Stuck to dead end, with the commitment of `Realize` capped at the word lengths. A stuck thread
`i` waits in an acquire part for product `c` of its partner `j`; its committed pair is allowed,
since both threads hold the products of their committed values. If `j` holds `c` at its committed
value, the step of `i` is excluded. Otherwise `j` took `c` in its own acquire part against `i` and
waits for some `c'` above `c` that `i` holds: at its committed value, then the discipline puts `c'`
below `c` unless the step of `i` is excluded; or in its acquire part, then below `c`.

Dead end to stuck, without the discipline. From the boundary of the dead end, each unfinished
thread has an acquire that its partner holds at its committed value, and the partner keeps it
while it stays in its acquire part. So every vector reached from the boundary lies in a box below
these acquires, and a reached vector of largest sum has no enabled thread.
-/

namespace Minerva.Process.Deadlock.Clock

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Minerva.Process.Deadlock.Exclusion

namespace PMaze

variable {Θ : Type*} [LinearOrder Θ] {N : ℕ} (P : PMaze Θ N)

/-- The ordering discipline. Thread `x` enters `c` and `c'` with its step from `q` against `y`;
`y` at `v` lies in `c'`, not in `c`, and enters `c` with its next step; the pairs `(v, q)` and
`(v + 1, q)` are allowed. Then `c'` is acquired first. -/
def Disc : Prop :=
  ∀ (x y : Θ) (q v : ℕ) (c c' : Fin N),
    c ∈ P.entered x y q → c' ∈ P.entered x y q →
    P.side y x c' v = true → P.side y x c v = false → P.side y x c (v + 1) = true →
    ¬P.toMaze.bad y x v q → ¬P.toMaze.bad y x (v + 1) q → c' < c

variable {P}

/-! ## Acquire parts -/

section Parts

private theorem bad_iff {i j : Θ} {p q : ℕ} :
    P.toMaze.bad i j p q ↔ ∃ c, P.side i j c p = true ∧ P.side j i c q = true :=
  Iff.rfl

/-- A block acquires in increasing index. -/
private theorem entered_sorted (i j : Θ) (p : ℕ) : (P.entered i j p).Pairwise (· < ·) :=
  (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by simpa using hab).filter _

/-- In a strictly increasing list, an entry before position `r` is below the entry at `r`. -/
private theorem lt_of_mem_take {α : Type*} [Preorder α] {L : List α}
    (hs : L.Pairwise (· < ·)) {b : α} {r : ℕ} (hb : b ∈ L.take r) (hr : r < L.length) :
    b < L[r] := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hb
  rw [List.getElem_take]
  have : t < r := by simp at ht; omega
  exact List.pairwise_iff_getElem.mp hs t r _ hr this

/-- The acquire at offset `r` of block `s` is the lock of the `r`-th entered product. -/
private theorem acqs_getElem {i j : Θ} {s r : ℕ} (hj : (P.steps i)[s]? = some j)
    (hr : r < (acqs P i s).length) :
    ∃ hr' : r < (P.entered i j (val P.toMaze i j s)).length,
      (acqs P i s)[r] = lockOf i j (P.entered i j (val P.toMaze i j s))[r] := by
  have hr' : r < (P.entered i j (val P.toMaze i j s)).length := by
    rw [acqs_of hj, List.length_map] at hr
    exact hr
  exact ⟨hr', by simp [acqs_of hj]⟩

/-- A thread that is not enabled sits in the acquire part of its first uncommitted block. -/
private theorem acq_pos {f : Θ → ℕ} {i : Θ} {m : ℕ} (hc : Commit P i (f i) m)
    (hx : f i ≤ (P.realize i).length) (hne : ¬Grid.Enabled P.realize f i) :
    ∃ r, f i = (pre P i m).length + r ∧ r ≤ (acqs P i m).length ∧
      (m < (P.steps i).length → r < (acqs P i m).length) := by
  by_cases hlt : f i < (pre P i m).length
  · exfalso
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := by
      cases m with
      | zero => simp [pre] at hlt
      | succ t => exact ⟨t, rfl⟩
    have hg := hc.2.1 t (Nat.lt_succ_self t)
    rw [length_pre_succ] at hlt
    have hr : f i - gate P i t < (rels P i t).length := by omega
    have hx' : f i = (pre P i t).length + (acqs P i t).length + (f i - gate P i t) := by
      unfold gate at hg ⊢
      omega
    have := get_rel i hr
    rw [← hx'] at this
    exact hne (enabled_of_release this)
  · refine ⟨f i - (pre P i m).length, by omega, ?_, fun hm => ?_⟩
    · by_cases hm : m < (P.steps i).length
      · have := hc.2.2 hm
        unfold gate at this
        omega
      · rw [pre_stable i (by omega)]
        rw [realize] at hx
        omega
    · have := hc.2.2 hm
      unfold gate at this
      omega

/-- A lock held in the acquire part of a block is a lock of the thread. -/
private theorem H_form {m : Θ} {s r : ℕ} (hr : r ≤ (acqs P m s).length)
    {l : Θ × Θ × Fin N} (hl : l ∈ Grid.H P.realize m ((pre P m s).length + r)) :
    ∃ j c, l = lockOf m j c := by
  rw [H_acq m hr, Finset.mem_union, List.mem_toFinset] at hl
  rcases hl with hl | hl
  · obtain ⟨j, c, -, rfl⟩ := mem_held_pre.mp hl
    exact ⟨j, c, rfl⟩
  · have hl := List.mem_of_mem_take hl
    cases hs : (P.steps m)[s]? with
    | none => simp [acqs_none hs] at hl
    | some j =>
      rw [acqs_of hs] at hl
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hl
      exact ⟨j, c, rfl⟩

/-- A thread that is not enabled at an acquire waits for a lock that another thread holds. -/
private theorem waits {f : Θ → ℕ} {i : Θ} {s r : ℕ} (hr : r < (acqs P i s).length)
    (hfr : f i = (pre P i s).length + r) (hne : ¬Grid.Enabled P.realize f i) :
    ∃ m, m ≠ i ∧ (acqs P i s)[r] ∈ Grid.H P.realize m (f m) := by
  have hget := get_acq i hr
  rw [← hfr] at hget
  simp only [Grid.Enabled, hget, not_forall, not_not] at hne
  obtain ⟨m, hm⟩ := hne
  refine ⟨m, fun h => ?_, hm⟩
  subst h
  rw [hfr] at hm
  exact acq_fresh m hr hm

end Parts

/-! ## Stuck to dead end -/

section Commit

/-- Fine to coarse: the committed vector of a reached vector is reached. -/
private theorem cReach_commit [Finite Θ] {f : Θ → ℕ} (hf : Grid.GReach P.realize f) :
    ∃ κ, CReach P.toMaze κ ∧ ∀ i, Commit P i (f i) (κ i) := by
  obtain ⟨κ, hκ, hc⟩ := cReach_commit_cap (fun i => (P.steps i).length) hf fun i => by
    rw [pre_stable i le_rfl]
    exact (Grid.legal_of_gReach hf).1 i
  refine ⟨κ, hκ, fun i => ?_⟩
  obtain ⟨m, hm, he⟩ := hc i
  rwa [he.trans (min_eq_left hm.1)]

/-- Under the discipline, at a reached vector with an unfinished thread and no enabled thread,
the committed vector is a dead end. -/
private theorem deadEnd_commit (hD : P.Disc) {f κ : Θ → ℕ} (hf : Grid.GReach P.realize f)
    (hc : ∀ i, Commit P i (f i) (κ i)) (hu : ∃ i, f i < (P.realize i).length)
    (hno : ∀ i, ¬Grid.Enabled P.realize f i) : DeadEnd P.toMaze κ := by
  have hL := Grid.legal_of_gReach hf
  choose r hfr hr hrl using fun i => acq_pos (hc i) (hL.1 i) (hno i)
  have hH : ∀ i, Grid.H P.realize i (f i) =
      held (pre P i (κ i)) ∪ ((acqs P i (κ i)).take (r i)).toFinset := fun i => by
    rw [hfr i, H_acq i (hr i)]
  -- A lock of `i` held by another thread is held by the partner it names.
  have hown : ∀ i m j c, m ≠ i → lockOf i j c ∈ Grid.H P.realize m (f m) → m = j := by
    intro i m j c hmi hm
    rw [hfr m] at hm
    obtain ⟨j', c', heq⟩ := H_form (hr m) hm
    exact (lockOf_cross heq.symm hmi).1
  refine ⟨?_, fun i ⟨j, hj, hbad⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := hu
    refine ⟨i, lt_of_not_ge fun hge => ?_⟩
    have h0 := hr i
    rw [acqs_none (List.getElem?_eq_none hge)] at h0
    have h1 := hfr i
    rw [pre_stable i hge] at h1
    rw [realize] at hi
    simp at h0
    omega
  · have hi : κ i < (P.steps i).length := (List.getElem?_eq_some_iff.mp hj).1
    have hij := ne_step hj
    -- The committed pair is allowed: its locks are held by both threads.
    have hleg : ¬P.toMaze.bad i j (val P.toMaze i j (κ i)) (val P.toMaze j i (κ j)) := by
      intro hb
      obtain ⟨d, h1, h2⟩ := bad_iff.mp hb
      have hi' : lockOf i j d ∈ Grid.H P.realize i (f i) := by
        rw [hH i]
        exact Finset.mem_union_left _ (mem_held_pre.mpr ⟨j, d, h1, rfl⟩)
      have hj' : lockOf i j d ∈ Grid.H P.realize j (f j) := by
        rw [hH j, lockOf_swap d hij]
        exact Finset.mem_union_left _ (mem_held_pre.mpr ⟨i, d, h2, rfl⟩)
      exact Finset.disjoint_left.mp (hL.2 i j hij) hi' hj'
    -- Thread `i` waits for product `c`.
    obtain ⟨hrE, hget⟩ := acqs_getElem hj (hrl i hi)
    obtain ⟨c, hcdef⟩ : ∃ c, (P.entered i j (val P.toMaze i j (κ i)))[r i] = c := ⟨_, rfl⟩
    have hcE : c ∈ P.entered i j (val P.toMaze i j (κ i)) := hcdef ▸ List.getElem_mem hrE
    obtain ⟨hc1, hc0⟩ := mem_entered.mp hcE
    obtain ⟨m, hmi, hm⟩ := waits (hrl i hi) (hfr i) (hno i)
    rw [hget, hcdef] at hm
    have hmj := hown i m j c hmi hm
    rw [hmj, hH j, lockOf_swap c hij, Finset.mem_union, List.mem_toFinset] at hm
    rcases hm with hm | hm
    · -- `j` holds `c` at its committed value: the pair `(v + 1, q)` is excluded.
      obtain ⟨j₂, c₂, hs₂, heq₂⟩ := mem_held_pre.mp hm
      obtain ⟨hj₂, hc₂⟩ := lockOf_inj heq₂
      rw [← hj₂, ← hc₂] at hs₂
      exact hbad (bad_iff.mpr ⟨c, hc1, hs₂⟩)
    · -- `j` took `c` in its own acquire part, so its block is against `i`.
      have hjn : κ j < (P.steps j).length := by
        refine lt_of_not_ge fun hge => ?_
        rw [acqs_none (List.getElem?_eq_none hge)] at hm
        simp at hm
      obtain ⟨i', hi'⟩ : ∃ i', (P.steps j)[κ j]? = some i' :=
        ⟨_, List.getElem?_eq_getElem hjn⟩
      rw [acqs_of hi', ← List.map_take] at hm
      obtain ⟨c₃, hc₃, heq₃⟩ := List.mem_map.mp hm
      obtain ⟨hii', hcc⟩ := lockOf_inj heq₃
      rw [hii'] at hi' hc₃
      rw [hcc] at hc₃
      -- `j` waits for `c'`, above `c`.
      obtain ⟨hrjE, hgetj⟩ := acqs_getElem hi' (hrl j hjn)
      obtain ⟨c', hc'def⟩ :
          ∃ c', (P.entered j i (val P.toMaze j i (κ j)))[r j] = c' := ⟨_, rfl⟩
      have hlt : c < c' := hc'def ▸ lt_of_mem_take (entered_sorted _ _ _) hc₃ hrjE
      have hc'E : c' ∈ P.entered j i (val P.toMaze j i (κ j)) := hc'def ▸ List.getElem_mem hrjE
      obtain ⟨m', hm'j, hm'⟩ := waits (hrl j hjn) (hfr j) (hno j)
      rw [hgetj, hc'def] at hm'
      have hm'i := hown j m' i c' hm'j hm'
      rw [hm'i, hH i, lockOf_swap c' hij.symm, Finset.mem_union, List.mem_toFinset] at hm'
      rcases hm' with hm' | hm'
      · -- `i` holds `c'` at its committed value: the discipline puts `c'` first.
        obtain ⟨j₄, c₄, hs₄, heq₄⟩ := mem_held_pre.mp hm'
        obtain ⟨hj₄, hc₄⟩ := lockOf_inj heq₄
        rw [← hj₄, ← hc₄] at hs₄
        exact lt_asymm hlt
          (hD j i _ _ c c' (List.mem_of_mem_take hc₃) hc'E hs₄ hc0 hc1 hleg hbad)
      · -- `i` took `c'` before `c`: opposite orders.
        rw [acqs_of hj, ← List.map_take] at hm'
        obtain ⟨c₅, hc₅, heq₅⟩ := List.mem_map.mp hm'
        obtain ⟨-, hc₅'⟩ := lockOf_inj heq₅
        rw [hc₅'] at hc₅
        exact lt_asymm hlt (hcdef ▸ lt_of_mem_take (entered_sorted _ _ _) hc₅ hrE)

end Commit

/-! ## Dead end to stuck -/

section Replay

/-- Coarse to fine: a dead end gives a reached vector with an unfinished thread and no enabled
thread. From the boundary of the dead end no thread passes an acquire that its partner holds
at its committed value, so the threads stay in a box, and a vector of largest sum is stuck. -/
private theorem stuck_of_deadEnd [Finite Θ] {k : Θ → ℕ} (hk : CReach P.toMaze k)
    (hd : DeadEnd P.toMaze k) :
    ∃ f, Grid.GReach P.realize f ∧ (∃ i, f i < (P.realize i).length) ∧
      ∀ i, ¬Grid.Enabled P.realize f i := by
  have hb := gReach_pre hk
  have hL := Grid.legal_of_gReach hb
  -- Each unfinished thread has an acquire that its partner holds at its committed value.
  have hρ : ∀ i, ∃ ρ, ρ ≤ (acqs P i (k i)).length ∧ (k i < (P.steps i).length →
      ∃ hρ : ρ < (acqs P i (k i)).length, ∃ j, (acqs P i (k i))[ρ] ∈ held (pre P j (k j))) := by
    intro i
    by_cases hi : k i < (P.steps i).length
    · obtain ⟨j, hj⟩ : ∃ j, (P.steps i)[k i]? = some j := ⟨_, List.getElem?_eq_getElem hi⟩
      have hij := ne_step hj
      have hbad : P.toMaze.bad i j (val P.toMaze i j (k i) + 1) (val P.toMaze j i (k j)) := by
        by_contra hb'
        exact hd.2 i ⟨j, hj, hb'⟩
      obtain ⟨d, h1, h2⟩ := bad_iff.mp hbad
      have h0 : P.side i j d (val P.toMaze i j (k i)) = false := by
        cases h : P.side i j d (val P.toMaze i j (k i)) with
        | false => rfl
        | true =>
          exfalso
          have hi' : lockOf i j d ∈ Grid.H P.realize i (pre P i (k i)).length := by
            rw [H_pre]
            exact mem_held_pre.mpr ⟨j, d, h, rfl⟩
          have hj' : lockOf i j d ∈ Grid.H P.realize j (pre P j (k j)).length := by
            rw [H_pre, lockOf_swap d hij]
            exact mem_held_pre.mpr ⟨i, d, h2, rfl⟩
          exact Finset.disjoint_left.mp (hL.2 i j hij) hi' hj'
      have hdE : d ∈ P.entered i j (val P.toMaze i j (k i)) := mem_entered.mpr ⟨h1, h0⟩
      obtain ⟨ρ, hρE, hρd⟩ := List.getElem_of_mem hdE
      have hρA : ρ < (acqs P i (k i)).length := by
        rw [acqs_of hj, List.length_map]
        exact hρE
      refine ⟨ρ, hρA.le, fun _ => ⟨hρA, j, ?_⟩⟩
      obtain ⟨hρE', he⟩ := acqs_getElem hj hρA
      rw [he, hρd, lockOf_swap d hij]
      exact mem_held_pre.mpr ⟨i, d, h2, rfl⟩
    · exact ⟨0, Nat.zero_le _, fun h => absurd h hi⟩
  choose ρ hρ0 hρb using hρ
  -- From the boundary, every thread stays between its boundary and its blocked acquire.
  have hinv : ∀ g, Relation.ReflTransGen (Grid.Step P.realize)
      (fun i => (pre P i (k i)).length) g →
      ∀ i, (pre P i (k i)).length ≤ g i ∧ g i ≤ (pre P i (k i)).length + ρ i := by
    intro g hg
    induction hg with
    | refl => exact fun i => ⟨le_rfl, Nat.le_add_right _ _⟩
    | @tail g g' _ hs ih =>
      obtain ⟨m, he, rfl⟩ := hs
      have hm : g m < (pre P m (k m)).length + ρ m := by
        refine lt_of_le_of_ne (ih m).2 fun heq => ?_
        by_cases hmk : k m < (P.steps m).length
        · obtain ⟨hρA, j, hheld⟩ := hρb m hmk
          have hget := get_acq m hρA
          rw [← heq] at hget
          simp only [Grid.Enabled, hget] at he
          apply he j
          have hgj : g j = (pre P j (k j)).length + (g j - (pre P j (k j)).length) := by
            have := (ih j).1
            omega
          have hle : g j - (pre P j (k j)).length ≤ (acqs P j (k j)).length := by
            have := (ih j).2
            have := hρ0 j
            omega
          rw [hgj, H_acq j hle]
          exact Finset.mem_union_left _ hheld
        · have hge : (P.steps m).length ≤ k m := by omega
          have hρz : ρ m = 0 := by
            have := hρ0 m
            rw [acqs_none (List.getElem?_eq_none hge)] at this
            simpa using this
          have hnone : (P.realize m)[g m]? = none := by
            rw [heq, hρz, Nat.add_zero, pre_stable m hge]
            exact List.getElem?_eq_none le_rfl
          simp only [Grid.Enabled, hnone] at he
      intro i
      by_cases hi : i = m
      · subst hi
        rw [Function.update_self]
        have := (ih i).1
        omega
      · rw [Function.update_of_ne hi]
        exact ih i
  haveI := Fintype.ofFinite Θ
  -- A step lowers the distance to the box corner.
  have hsum : ∀ g, Relation.ReflTransGen (Grid.Step P.realize)
      (fun i => (pre P i (k i)).length) g → ∀ m, Grid.Enabled P.realize g m →
      (Finset.univ.sum fun i => (pre P i (k i)).length + ρ i - Function.update g m (g m + 1) i) <
        Finset.univ.sum fun i => (pre P i (k i)).length + ρ i - g i := by
    intro g hg m he
    have h' := (hinv _ (hg.tail ⟨m, he, rfl⟩) m).2
    rw [Function.update_self] at h'
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : i = m
      · subst hi
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hi]
    · exact ⟨m, Finset.mem_univ _, by rw [Function.update_self]; omega⟩
  have key : ∀ n g, Relation.ReflTransGen (Grid.Step P.realize)
      (fun i => (pre P i (k i)).length) g →
      (Finset.univ.sum fun i => (pre P i (k i)).length + ρ i - g i) ≤ n →
      ∃ f, Relation.ReflTransGen (Grid.Step P.realize) (fun i => (pre P i (k i)).length) f ∧
        ∀ i, ¬Grid.Enabled P.realize f i := by
    intro n
    induction n with
    | zero =>
      intro g hg hn
      refine ⟨g, hg, fun m he => ?_⟩
      have := hsum g hg m he
      omega
    | succ n ih =>
      intro g hg hn
      by_cases h : ∃ m, Grid.Enabled P.realize g m
      · obtain ⟨m, he⟩ := h
        exact ih _ (hg.tail ⟨m, he, rfl⟩) (by have := hsum g hg m he; omega)
      · exact ⟨g, hg, fun m he => h ⟨m, he⟩⟩
  obtain ⟨f, hbf, hno⟩ := key _ _ Relation.ReflTransGen.refl le_rfl
  refine ⟨f, Relation.ReflTransGen.trans hb hbf, ?_, hno⟩
  obtain ⟨i, hi⟩ := hd.1
  obtain ⟨hρA, -⟩ := hρb i hi
  have h1 := (hinv f hbf i).2
  have h2 := length_pre_succ (P := P) i (k i)
  have h3 := length_pre_le (P := P) i (k i + 1)
  unfold gate at h2
  exact ⟨i, by omega⟩

end Replay

variable (P)

/-- Under the discipline the lock program reaches a stuck state iff the maze reaches a dead
end. -/
theorem stuck_iff_deadEnd [Finite Θ] (hD : P.Disc) :
    system.closure (Stuck system Final) (root P.realize) ↔
      ∃ k, CReach P.toMaze k ∧ DeadEnd P.toMaze k := by
  rw [Grid.stuck_iff]
  constructor
  · rintro ⟨f, hf, hu, hno⟩
    obtain ⟨κ, hκ, hc⟩ := cReach_commit hf
    exact ⟨κ, hκ, deadEnd_commit hD hf hc hu hno⟩
  · rintro ⟨k, hk, hd⟩
    exact stuck_of_deadEnd hk hd

end PMaze

end Minerva.Process.Deadlock.Clock

/-- info: 'Minerva.Process.Deadlock.Clock.PMaze.stuck_iff_deadEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clock.PMaze.stuck_iff_deadEnd
