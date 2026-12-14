import Cubical.Model

/-! # Greedy simplicial elimination in the extracted kernel

Total Hoare triples for the generated `table.covers`, `table.simplicial`, `table.pick` and
`table.eliminate`, against predicates on `(adj.val[v]!).val[a]!` (row `v`, column `a`) and on
the `removed` array, and `eliminate_sound`.

What the Rust checks: `simplicial v` reads the neighbours `a` of `v` in row `v`, and `covers`
reads `adj[a][b]` for every remaining neighbour `b` of `v` other than `v` and `a`. Since `a`
ranges over all remaining neighbours, both `adj[a][b]` and `adj[b][a]` are checked for every
two distinct remaining neighbours, so `eliminate_sound` needs no symmetry hypothesis. No input
reaches a `fail` branch: every index is checked against `K` first, and the guard `v < K`
before `removed[v] = true` in `eliminate` is never false. -/

open Aeneas Aeneas.Std Result

namespace cubical

namespace elim

/-- A bounded list read is the total read. -/
theorem getElem_eq_bang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) :
    l[i] = l[i]! := (getElem!_pos l i h).symm

/-- Reading a list of flags after raising one. -/
theorem set_true_get (l : List Bool) (i j : ℕ) (hi : i < l.length) :
    (l.set i true)[j]! = if j = i then true else l[j]! := by
  split
  · subst_vars
    exact List.set_getElem!_eq l j j true ⟨hi, rfl⟩
  · exact List.set_getElem!_ne l i j true (Or.inl (Ne.symm ‹_›))

/-- The initial array of `eliminate` has no flag raised, in range or not. -/
theorem repeat_false_get (K : Usize) (j : ℕ) : (Array.repeat K false).val[j]! = false := by
  rw [Array.repeat_val]
  by_cases h : j < K.val
  · exact List.getElem!_replicate false h
  · exact List.getElem!_replicate_eq_default false (by omega)

end elim

/-- `a` covers the remaining neighbourhood of `v`: both are in range, and `a` is adjacent
(row `a`) to every remaining neighbour `b` (row `v`) of `v` other than `v` and `a`. -/
def Covers {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K) (v a : ℕ) :
    Prop :=
  v < K.val ∧ a < K.val ∧ ∀ b, b < K.val → b ≠ v → b ≠ a → removed.val[b]! = false →
    (adj.val[v]!).val[b]! = true → (adj.val[a]!).val[b]! = true

/-- The loop of `covers` scans `b` upward; the flag says whether the prefix is covered. -/
theorem covers_loop_spec {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (v a : Usize) (all : Bool) (hall : all = true ↔ v.val < K.val ∧ a.val < K.val) :
    table.covers_loop adj removed v a all 0#usize ⦃ r =>
      (r = true ↔ Covers adj removed v.val a.val) ⦄ := by
  unfold table.covers_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ v.val < K.val ∧ a.val < K.val ∧ ∀ b, b < st.2.val → b ≠ v.val →
        b ≠ a.val → removed.val[b]! = false →
        (adj.val[v.val]!).val[b]! = true → (adj.val[a.val]!).val[b]! = true))
    (post := fun r => (r = true ↔ Covers adj removed v.val a.val))
    (body := fun (all1, b1) => table.covers_loop.body adj removed v a all1 b1)
    (x := (all, 0#usize))
  · rintro ⟨all, b⟩ ⟨hb, hw⟩
    simp only at hb hw
    unfold table.covers_loop.body
    step* +splitIte
    · have hvk : v.val < K.val := (hw.mp ‹_›).1
      have hak : a.val < K.val := (hw.mp ‹_›).2.1
      have hbk : b.val < K.val := by scalar_tac
      apply WP.spec_bind (Pₘ := fun all1 => (all1 = true ↔ (b.val ≠ v.val → b.val ≠ a.val →
        removed.val[b.val]! = false → (adj.val[v.val]!).val[b.val]! = true →
        (adj.val[a.val]!).val[b.val]! = true)))
      · split_ifs with h1 h2
        · have hbv : b.val ≠ v.val := by simp at h1; scalar_tac
          have hba : b.val ≠ a.val := by simp at h2; scalar_tac
          step* +splitIte
          all_goals simp only [elim.getElem_eq_bang] at *
          all_goals grind
        · have hba : b.val = a.val := by simp at h2; scalar_tac
          simp [hba]
        · have hbv : b.val = v.val := by simp at h1; scalar_tac
          simp [hbv]
      · intro all1 hall1
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hall1]
        have hprefix := (hw.mp ‹all = true›).2.2
        constructor
        · intro h
          refine ⟨hvk, hak, fun c hc => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show c < b.val + 1 by scalar_tac) with hc | rfl
          · exact hprefix c hc
          · exact h
        · rintro ⟨_, _, h⟩
          exact h b.val (by scalar_tac)
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨h1, h2, h3⟩
      exact ‹¬all = true› (hw.mpr ⟨h1, h2, fun c hc => h3 c (by omega)⟩)
    · have hbk : b.val = K.val := by scalar_tac
      simp only [hw, Covers, hbk]
  · refine ⟨by simp, ?_⟩
    simp only [hall]
    simp

/-- `covers adj removed v a`: both in range, and `a` is adjacent (row `a`) to every remaining
neighbour `b` (row `v`) of `v` other than `v` and `a`. -/
@[step]
theorem covers_spec {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (v a : Usize) :
    table.covers adj removed v a ⦃ r => (r = true ↔ Covers adj removed v.val a.val) ⦄ := by
  unfold table.covers
  split_ifs with h
  · simp only [bind_tc_ok]
    apply covers_loop_spec
    simp only [decide_eq_true_eq]
    constructor
    · intro h'; exact ⟨by scalar_tac, by scalar_tac⟩
    · intro h'; scalar_tac
  · simp only [bind_tc_ok]
    apply covers_loop_spec
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h'; scalar_tac

/-- `v` is simplicial among the remaining vertices: `v` is in range, and every two distinct
remaining neighbours `a`, `b` of `v` (row `v`) are adjacent (row `a`), in both orders since
the pair is unordered here. -/
def Simplicial {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K) (v : ℕ) :
    Prop :=
  v < K.val ∧ ∀ a b, a < K.val → b < K.val → a ≠ v → b ≠ v → a ≠ b →
    removed.val[a]! = false → removed.val[b]! = false →
    (adj.val[v]!).val[a]! = true → (adj.val[v]!).val[b]! = true →
    (adj.val[a]!).val[b]! = true

/-- Simpliciality is coverage by every remaining neighbour, as the Rust computes it. -/
theorem simplicial_iff_covers {K : Usize} (adj : Array (Array Bool K) K)
    (removed : Array Bool K) (v : ℕ) :
    Simplicial adj removed v ↔ v < K.val ∧ ∀ a, a < K.val → a ≠ v →
      removed.val[a]! = false → (adj.val[v]!).val[a]! = true → Covers adj removed v a := by
  constructor
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun a ha hav hra hva =>
      ⟨hv, ha, fun b hb hbv hba hrb hvb => h a b ha hb hav hbv (Ne.symm hba) hra hrb hva hvb⟩⟩
  · rintro ⟨hv, h⟩
    exact ⟨hv, fun a b ha hb hav hbv hab hra hrb hva hvb =>
      (h a ha hav hra hva).2.2 b hb hbv (Ne.symm hab) hrb hvb⟩

/-- The loop of `simplicial` scans `a` upward; the flag says whether every remaining
neighbour in the prefix covers. -/
theorem simplicial_loop_spec {K : Usize} (adj : Array (Array Bool K) K)
    (removed : Array Bool K) (v : Usize) (all : Bool) (hall : all = true ↔ v.val < K.val) :
    table.simplicial_loop adj removed v all 0#usize ⦃ r =>
      (r = true ↔ Simplicial adj removed v.val) ⦄ := by
  unfold table.simplicial_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ v.val < K.val ∧ ∀ a, a < st.2.val → a ≠ v.val →
        removed.val[a]! = false → (adj.val[v.val]!).val[a]! = true →
        Covers adj removed v.val a))
    (post := fun r => (r = true ↔ Simplicial adj removed v.val))
    (body := fun (all1, a1) => table.simplicial_loop.body adj removed v all1 a1)
    (x := (all, 0#usize))
  · rintro ⟨all, a⟩ ⟨ha, hw⟩
    simp only at ha hw
    unfold table.simplicial_loop.body
    step* +splitIte
    · have hvk : v.val < K.val := (hw.mp ‹_›).1
      have hak : a.val < K.val := by scalar_tac
      apply WP.spec_bind (Pₘ := fun all1 => (all1 = true ↔ (a.val ≠ v.val →
        removed.val[a.val]! = false → (adj.val[v.val]!).val[a.val]! = true →
        Covers adj removed v.val a.val)))
      · split_ifs with h1
        · have hav : a.val ≠ v.val := by simp at h1; scalar_tac
          step* +splitIte
          all_goals simp only [elim.getElem_eq_bang] at *
          all_goals grind
        · have hav : a.val = v.val := by simp at h1; scalar_tac
          simp [hav]
      · intro all1 hall1
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hall1]
        have hprefix := (hw.mp ‹all = true›).2
        constructor
        · intro h
          refine ⟨hvk, fun c hc => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show c < a.val + 1 by scalar_tac) with hc | rfl
          · exact hprefix c hc
          · exact h
        · rintro ⟨_, h⟩
          exact h a.val (by scalar_tac)
    · simp only [Bool.false_eq_true, false_iff, simplicial_iff_covers]
      rintro ⟨h1, h2⟩
      exact ‹¬all = true› (hw.mpr ⟨h1, fun c hc => h2 c (by omega)⟩)
    · have hak : a.val = K.val := by scalar_tac
      simp only [hw, simplicial_iff_covers, hak]
  · refine ⟨by simp, ?_⟩
    simp only [hall]
    simp

/-- `simplicial adj removed v`: `v` is in range and every two distinct remaining neighbours
`a`, `b` of `v` (row `v`, both orders) are adjacent (row `a`). -/
@[step]
theorem simplicial_spec {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (v : Usize) :
    table.simplicial adj removed v ⦃ r => (r = true ↔ Simplicial adj removed v.val) ⦄ := by
  unfold table.simplicial
  apply simplicial_loop_spec
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> scalar_tac

/-- What `pick` returns: the least remaining simplicial vertex, or `none` when there is none. -/
def PickPost {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (o : Option Usize) : Prop :=
  (∀ w : Usize, o = some w → w.val < K.val ∧ removed.val[w.val]! = false ∧
      Simplicial adj removed w.val ∧
      ∀ u, u < w.val → removed.val[u]! = false → ¬ Simplicial adj removed u) ∧
  (o = none → ∀ u, u < K.val → removed.val[u]! = false → ¬ Simplicial adj removed u)

/-- A raised stop flag carries the vertex found. -/
theorem pickPost_of_found {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (found : Option Usize) (v : Usize) (hv : v.val ≤ K.val)
    (h : ∃ w : Usize, found = some w ∧ w.val + 1 = v.val ∧
      removed.val[w.val]! = false ∧ Simplicial adj removed w.val ∧
      ∀ u, u < w.val → removed.val[u]! = false → ¬ Simplicial adj removed u) :
    PickPost adj removed found := by
  obtain ⟨w, rfl, hw1, hrw, hsw, hmin⟩ := h
  refine ⟨fun w' h' => ?_, fun h' => absurd h' (by simp)⟩
  cases h'
  exact ⟨by omega, hrw, hsw, hmin⟩

/-- The loop of `pick` scans `v` upward and stops after the first remaining simplicial
vertex. -/
theorem pick_loop_spec {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K) :
    table.pick_loop adj removed none false 0#usize ⦃ o => PickPost adj removed o ⦄ := by
  unfold table.pick_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Option Usize × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Option Usize × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = false → st.1 = none ∧
        ∀ u, u < st.2.2.val → removed.val[u]! = false → ¬ Simplicial adj removed u) ∧
      (st.2.1 = true → ∃ w : Usize, st.1 = some w ∧ w.val + 1 = st.2.2.val ∧
        removed.val[w.val]! = false ∧ Simplicial adj removed w.val ∧
        ∀ u, u < w.val → removed.val[u]! = false → ¬ Simplicial adj removed u))
    (post := fun o => PickPost adj removed o)
    (body := fun (found1, stop1, v1) => table.pick_loop.body adj removed found1 stop1 v1)
    (x := (none, false, 0#usize))
  · rintro ⟨found, stop, v⟩ ⟨hv, hf, ht⟩
    simp only at hv hf ht
    unfold table.pick_loop.body
    step* +splitIte
    · exact pickPost_of_found adj removed found v hv (ht ‹_›)
    · have hvk : v.val < K.val := by scalar_tac
      obtain ⟨hfn, hpre⟩ := hf (by simpa using ‹¬stop = true›)
      subst hfn
      simp only [elim.getElem_eq_bang] at b_post
      apply WP.spec_bind (Pₘ := fun (p : Option Usize × Bool) =>
        (p.2 = true → p.1 = some v ∧ removed.val[v.val]! = false ∧
          Simplicial adj removed v.val) ∧
        (p.2 = false → p.1 = none ∧
          (removed.val[v.val]! = false → ¬ Simplicial adj removed v.val)))
      · split_ifs with h1
        · simp only [WP.spec_ok]
          have hr : removed.val[v.val]! = true := b_post ▸ h1
          simp [hr]
        · step*
          have hr : removed.val[v.val]! = false := by rw [← b_post]; simpa using h1
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, WP.spec_ok]
            simp_all
          · simp only [↓reduceIte, bind_tc_ok, WP.spec_ok]
            simp_all
      · rintro ⟨found1, stop1⟩ ⟨hp1, hp2⟩
        simp only at hp1 hp2
        step*
        refine ⟨by scalar_tac, fun hs => ?_, fun hs => ?_, by scalar_tac⟩
        · obtain ⟨hfo, hns⟩ := hp2 hs
          refine ⟨hfo, fun u hu hru => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show u < v.val + 1 by scalar_tac) with hu | rfl
          · exact hpre u hu hru
          · exact hns hru
        · obtain ⟨hfo, hrv, hsv⟩ := hp1 hs
          exact ⟨v, hfo, by scalar_tac, hrv, hsv, hpre⟩
    · cases stop
      · obtain ⟨hfn, hpre⟩ := hf rfl
        subst hfn
        have hvk : v.val = K.val := by scalar_tac
        refine ⟨fun w h => absurd h (by simp), fun _ => ?_⟩
        exact fun u hu => hpre u (by omega)
      · exact pickPost_of_found adj removed found v hv (ht rfl)
  · refine ⟨by simp, fun _ => ⟨rfl, fun u hu => absurd hu (by simp)⟩, fun h => absurd h (by simp)⟩

/-- `pick adj removed`: on `some w`, `w < K` is the least remaining vertex simplicial among
the remaining; on `none`, no remaining vertex is simplicial. -/
@[step]
theorem pick_spec {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K) :
    table.pick adj removed ⦃ o => PickPost adj removed o ⦄ := by
  unfold table.pick
  exact pick_loop_spec adj removed

/-- The number of removed vertices. -/
def removedCount {K : Usize} (removed : Array Bool K) : ℕ :=
  ((Finset.range K.val).filter (fun x => removed.val[x]! = true)).card

/-- Raising a flag that was down adds one to the count. -/
theorem removedCount_set {K : Usize} (removed : Array Bool K) (v : ℕ) (hv : v < K.val)
    (hr : removed.val[v]! = false) :
    ((Finset.range K.val).filter (fun x => (removed.val.set v true)[x]! = true)).card =
      removedCount removed + 1 := by
  have hl : v < removed.val.length := by simp [hv]
  have heq : (Finset.range K.val).filter (fun x => (removed.val.set v true)[x]! = true) =
      insert v ((Finset.range K.val).filter (fun x => removed.val[x]! = true)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      elim.set_true_get _ _ _ hl]
    by_cases hx : x = v
    · simp [hx, hv]
    · simp [hx]
  rw [heq, Finset.card_insert_of_notMem]
  · rfl
  · rw [Finset.mem_filter, hr]
    simp

/-- A full count means every vertex is removed. -/
theorem removedCount_full {K : Usize} (removed : Array Bool K) (h : removedCount removed = K.val)
    (v : ℕ) (hv : v < K.val) : removed.val[v]! = true := by
  have h' : ((Finset.range K.val).filter (fun x => removed.val[x]! = true)).card =
      (Finset.range K.val).card := by rw [Finset.card_range]; exact h
  exact Finset.card_filter_eq_iff.mp h' v (Finset.mem_range.mpr hv)

/-- The conclusion of `eliminate_sound`: a numbering of the vertices in which the later
neighbours of every vertex are pairwise adjacent. -/
def PerfectOrder {K : Usize} (adj : Array (Array Bool K) K) : Prop :=
  ∃ rank : Fin K.val → ℕ, Function.Injective rank ∧
    ∀ v a b : Fin K.val, (adj.val[v.val]!).val[a.val]! = true →
      (adj.val[v.val]!).val[b.val]! = true → rank v < rank a → rank v < rank b → a ≠ b →
        (adj.val[a.val]!).val[b.val]! = true

/-- The invariant of the rounds of `eliminate`: the removed vertices carry distinct ranks
below the round, and for a removed vertex `v` any two distinct neighbours `a`, `b` not removed
before `v` (not removed, or removed with a larger rank) are adjacent. -/
def ElimInv {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (round : ℕ) : Prop :=
  ∃ rank : ℕ → ℕ,
    (∀ v, v < K.val → removed.val[v]! = true → rank v < round) ∧
    (∀ v w, v < K.val → w < K.val → removed.val[v]! = true → removed.val[w]! = true →
      rank v = rank w → v = w) ∧
    (∀ v a b, v < K.val → a < K.val → b < K.val → removed.val[v]! = true →
      (adj.val[v]!).val[a]! = true → (adj.val[v]!).val[b]! = true → a ≠ b →
      (removed.val[a]! = true → rank v < rank a) → (removed.val[b]! = true → rank v < rank b) →
      (adj.val[a]!).val[b]! = true)

/-- Before the first round nothing is removed. -/
theorem elimInv_init {K : Usize} (adj : Array (Array Bool K) K) :
    ElimInv adj (Array.repeat K false) 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp

/-- A round that removes nothing keeps the invariant. -/
theorem elimInv_mono {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (round : ℕ) (h : ElimInv adj removed round) : ElimInv adj removed (round + 1) := by
  obtain ⟨rank, hlt, hinj, hpeo⟩ := h
  exact ⟨rank, fun v hv hrv => Nat.lt_succ_of_lt (hlt v hv hrv), hinj, hpeo⟩

/-- Removing a remaining simplicial vertex `w` with rank `round` keeps the invariant. -/
theorem elimInv_step {K : Usize} (adj : Array (Array Bool K) K) (removed : Array Bool K)
    (round : ℕ) (w : Usize) (hinv : ElimInv adj removed round) (hw : w.val < K.val)
    (hr : removed.val[w.val]! = false) (hs : Simplicial adj removed w.val) :
    ElimInv adj (removed.set w true) (round + 1) := by
  obtain ⟨rank, hlt, hinj, hpeo⟩ := hinv
  have hl : w.val < removed.val.length := by simp [hw]
  have hget : ∀ x, (removed.set w true).val[x]! =
      if x = w.val then true else removed.val[x]! := by
    intro x; rw [Array.set_val_eq]; exact elim.set_true_get _ _ _ hl
  -- A neighbour of `w` not removed before `w` in the new numbering was not removed.
  have later : ∀ c, c < K.val →
      ((removed.set w true).val[c]! = true →
        (if w.val = w.val then round else rank w.val) < (if c = w.val then round else rank c)) →
      c ≠ w.val ∧ removed.val[c]! = false := by
    intro c hc h
    rw [hget] at h
    by_cases hcw : c = w.val
    · simp [hcw] at h
    · simp only [hcw, ↓reduceIte] at h
      refine ⟨hcw, ?_⟩
      cases hrc : removed.val[c]!
      · rfl
      · exact absurd (h hrc) (Nat.not_lt.mpr (Nat.le_of_lt (hlt c hc hrc)))
  -- A vertex removed in an earlier round keeps its rank.
  have earlier : ∀ x c, x ≠ w.val →
      ((removed.set w true).val[c]! = true →
        (if x = w.val then round else rank x) < (if c = w.val then round else rank c)) →
      removed.val[c]! = true → rank x < rank c := by
    intro x c hxw h hrc
    have hcw : c ≠ w.val := by rintro rfl; rw [hr] at hrc; exact absurd hrc (by simp)
    have h' := h (by rw [hget]; simp [hcw, hrc])
    simpa [hxw, hcw] using h'
  refine ⟨fun x => if x = w.val then round else rank x, ?_, ?_, ?_⟩
  · intro x hx hrx
    rw [hget] at hrx
    by_cases hxw : x = w.val
    · simp [hxw]
    · simp only [hxw, ↓reduceIte] at hrx ⊢
      exact Nat.lt_succ_of_lt (hlt x hx hrx)
  · intro x y hx hy hrx hry hxy
    rw [hget] at hrx hry
    by_cases hxw : x = w.val <;> by_cases hyw : y = w.val
    · rw [hxw, hyw]
    · simp only [hxw, hyw, ↓reduceIte] at hrx hry hxy
      exact absurd hxy (Nat.ne_of_gt (hlt y hy hry))
    · simp only [hxw, hyw, ↓reduceIte] at hrx hry hxy
      exact absurd hxy (Nat.ne_of_lt (hlt x hx hrx))
    · simp only [hxw, hyw, ↓reduceIte] at hrx hry hxy
      exact hinj x y hx hy hrx hry hxy
  · intro x a b hx ha hb hrx hxa hxb hab hra hrb
    by_cases hxw : x = w.val
    · subst hxw
      obtain ⟨haw, hra'⟩ := later a ha hra
      obtain ⟨hbw, hrb'⟩ := later b hb hrb
      exact hs.2 a b ha hb haw hbw hab hra' hrb' hxa hxb
    · rw [hget] at hrx
      simp only [hxw, ↓reduceIte] at hrx
      exact hpeo x a b hx ha hb hrx hxa hxb hab (earlier x a hxw hra) (earlier x b hxw hrb)

/-- After `K` rounds with `K` removals the ranks number all the vertices. -/
theorem perfectOrder_of_elimInv {K : Usize} (adj : Array (Array Bool K) K)
    (removed : Array Bool K) (hinv : ElimInv adj removed K.val)
    (hc : removedCount removed = K.val) : PerfectOrder adj := by
  obtain ⟨rank, _, hinj, hpeo⟩ := hinv
  have hall := removedCount_full removed hc
  refine ⟨fun v => rank v.val, fun v w h =>
    Fin.ext (hinj v.val w.val v.isLt w.isLt (hall _ v.isLt) (hall _ w.isLt) h), ?_⟩
  intro v a b hva hvb hra hrb hab
  exact hpeo v.val a.val b.val v.isLt a.isLt b.isLt (hall _ v.isLt) hva hvb
    (fun h => hab (Fin.ext h)) (fun _ => hra) (fun _ => hrb)

/-- The rounds of `eliminate`, from the empty removal set. -/
theorem eliminate_loop_spec {K : Usize} (adj : Array (Array Bool K) K) :
    table.eliminate_loop adj (Array.repeat K false) true 0#usize ⦃ r =>
      r = true → PerfectOrder adj ⦄ := by
  unfold table.eliminate_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Bool K × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Array Bool K × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = true → removedCount st.1 = st.2.2.val) ∧ ElimInv adj st.1 st.2.2.val)
    (post := fun r => r = true → PerfectOrder adj)
    (body := fun (removed1, ok2, round1) => table.eliminate_loop.body adj removed1 ok2 round1)
    (x := (Array.repeat K false, true, 0#usize))
  · rintro ⟨removed, ok1, round⟩ ⟨hr, hc, hi⟩
    simp only at hr hc hi
    unfold table.eliminate_loop.body
    step* +splitIte +splitMatch
    · refine ⟨by scalar_tac, fun h => absurd h (by simp), ?_, by scalar_tac⟩
      rw [round1_post]
      exact elimInv_mono adj removed _ hi
    · obtain ⟨hvk, hrv, hsv, _⟩ := o_post.1 v ‹o = some v›
      subst a_post
      refine ⟨by scalar_tac, fun _ => ?_, ?_, by scalar_tac⟩
      · simp only [removedCount, Array.set_val_eq]
        rw [removedCount_set removed v.val hvk hrv, hc ‹ok1 = true›, round1_post]
      · rw [round1_post]
        exact elimInv_step adj removed _ v hi hvk hrv hsv
    · exact absurd (o_post.1 v ‹o = some v›).1 (by scalar_tac)
    · intro hok
      have hrk : round.val = K.val := by scalar_tac
      exact perfectOrder_of_elimInv adj removed (hrk ▸ hi) (by rw [hc hok, hrk])
  · refine ⟨by simp, fun _ => ?_, elimInv_init adj⟩
    simp [removedCount]

/-- `eliminate adj` is total, and on `true` the vertices carry a perfect elimination
numbering of `adj` read row by row. -/
@[step]
theorem eliminate_spec {K : Usize} (adj : Array (Array Bool K) K) :
    table.eliminate adj ⦃ r => r = true → PerfectOrder adj ⦄ := by
  unfold table.eliminate
  exact eliminate_loop_spec adj

/-- `eliminate` certifies a perfect elimination order. -/
theorem eliminate_sound {K : Usize} (adj : Array (Array Bool K) K)
    (h : table.eliminate adj = ok true) :
    ∃ rank : Fin K.val → ℕ, Function.Injective rank ∧
      ∀ v a b : Fin K.val, (adj.val[v.val]!).val[a.val]! = true →
        (adj.val[v.val]!).val[b.val]! = true → rank v < rank a → rank v < rank b → a ≠ b →
          (adj.val[a.val]!).val[b.val]! = true := by
  have hs := eliminate_spec adj
  rw [h, WP.spec_ok] at hs
  exact hs rfl

end cubical

/-- info: 'cubical.elim.getElem_eq_bang' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.elim.getElem_eq_bang

/-- info: 'cubical.elim.set_true_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.elim.set_true_get

/-- info: 'cubical.elim.repeat_false_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.elim.repeat_false_get

/-- info: 'cubical.covers_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.covers_loop_spec

/-- info: 'cubical.covers_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.covers_spec

/-- info: 'cubical.simplicial_iff_covers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.simplicial_iff_covers

/-- info: 'cubical.simplicial_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.simplicial_loop_spec

/-- info: 'cubical.simplicial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.simplicial_spec

/-- info: 'cubical.pickPost_of_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pickPost_of_found

/-- info: 'cubical.pick_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pick_loop_spec

/-- info: 'cubical.pick_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pick_spec

/-- info: 'cubical.removedCount_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.removedCount_set

/-- info: 'cubical.removedCount_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.removedCount_full

/-- info: 'cubical.elimInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.elimInv_init

/-- info: 'cubical.elimInv_mono' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.elimInv_mono

/-- info: 'cubical.elimInv_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.elimInv_step

/-- info: 'cubical.perfectOrder_of_elimInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.perfectOrder_of_elimInv

/-- info: 'cubical.eliminate_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_loop_spec

/-- info: 'cubical.eliminate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_spec

/-- info: 'cubical.eliminate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eliminate_sound
