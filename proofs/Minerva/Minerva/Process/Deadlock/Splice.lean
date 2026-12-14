import Minerva.Process.Deadlock.Projection

/-!
# Words inside longer words: windows, embeddings and solo runs

## The question

A reduction between lock programs writes source words inside longer target words,
under a renaming of the locks. Which runs of the target are runs of the source, and
which runs of the source are runs of the target?

## What the module owns

* `Op.map e`: an operation under a map `e` of the locks. For injective `e` the held
  set of a mapped word is the image of the held set (`held_map`), and it lies in the
  held set from any start (`image_held_subset`). Held sets grow with the start
  (`foldl_record_mono`).
* `reach_window`, the pull-back. Let distinct target threads `c k` play distinct
  source roles `r k`. In a reachable target state, let the executed prefix of each
  `c k` end with a mapped prefix `u k` of the word of `r k`: a window. Then the
  source reaches the state where each role `r k` has executed `u k` and every other
  role is at its root. The proof replays the window steps in their order. A window
  acquire is enabled because a lock held in the source is held by the same window in
  the target; a window release is enabled by `WF` of the source. Nothing is assumed
  of the target words outside the windows, of the locks outside the image of `e`, or
  of the target threads outside the range of `c`.
* `reach_embed`, the push-forward. In a target state (reachable or not), let each
  thread `c i` be at a mapped copy of the whole source word of `i`, followed by any
  tail, with every mapped lock free. Then each source run is a target run: positions
  and holders agree through `c` and `e`, and nothing else moves. `waitsFor_embed`
  carries a wait-for edge.
* `reach_solo`: one thread runs a word alone. The locks that the word acquires are
  free at the start and each release is of a lock that the run holds. The run either
  completes with exactly the held set of the word, or it stops at an acquire of a
  lock that the thread holds: a wait-for cycle of length one. No premise excludes
  the re-acquire.

## Non-claims

`reach_window` does not say that the target and the source agree outside the
windows: a target thread outside the range of `c` can hold mapped locks. It keeps
`WF` of the source: without it a window release of an unheld lock can fire in the
target through a lock that the prefix before the window left held. `reach_embed`
needs every mapped lock free at the start; it does not carry a source run into a
target that already uses them. `reach_solo` is about the given start state, with no
claim that the state is reachable. These are model theorems over the script
semantics of `Locks`. They make no claim about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Locks

/-- An operation under a map of the locks. -/
def Op.map {L M : Type*} (e : L → M) : Op L → Op M
  | .acquire l => .acquire (e l)
  | .release l => .release (e l)

end Minerva.Process.Deadlock.Locks

namespace Minerva.Process.Deadlock.Splice

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L M ι κ Θ : Type*}

/-! ## Held sets -/

section Held

variable [DecidableEq L] [DecidableEq M]

theorem record_mono {H H' : Finset L} (h : H ⊆ H') (op : Op L) :
    record H op ⊆ record H' op := by
  cases op with
  | acquire l => exact Finset.insert_subset_insert l h
  | release l => exact Finset.erase_subset_erase l h

/-- A larger start gives a larger held set. -/
theorem foldl_record_mono :
    ∀ (u : List (Op L)) {H H' : Finset L}, H ⊆ H' → u.foldl record H ⊆ u.foldl record H'
  | [], _, _, h => h
  | op :: u, _, _, h => foldl_record_mono u (record_mono h op)

/-- The held set of a concatenation: run the second word from the held set of the
first. -/
theorem held_cat (u v : List (Op L)) : held (u ++ v) = v.foldl record (held u) := by
  simp [held]

theorem record_map {e : L → M} (he : Function.Injective e) (H : Finset L) (op : Op L) :
    record (H.image e) (op.map e) = (record H op).image e := by
  cases op with
  | acquire l => simp [Op.map, record, Finset.image_insert]
  | release l => simp [Op.map, record, Finset.image_erase he]

theorem foldl_record_map {e : L → M} (he : Function.Injective e) :
    ∀ (u : List (Op L)) (H : Finset L),
      (u.map (Op.map e)).foldl record (H.image e) = (u.foldl record H).image e
  | [], _ => rfl
  | op :: u, H => by
    rw [List.map_cons, List.foldl_cons, record_map he, foldl_record_map he u, List.foldl_cons]

/-- Under an injective map of the locks, the held set of the mapped word is the image
of the held set. -/
theorem held_map {e : L → M} (he : Function.Injective e) (u : List (Op L)) :
    held (u.map (Op.map e)) = (held u).image e := by
  simpa [held] using foldl_record_map he u ∅

/-- From any start, the mapped word holds the image of its held set. -/
theorem image_held_subset {e : L → M} (he : Function.Injective e) (H : Finset M)
    (u : List (Op L)) : (held u).image e ⊆ (u.map (Op.map e)).foldl record H := by
  rw [← held_map he]
  exact foldl_record_mono _ (Finset.empty_subset H)

omit [DecidableEq L] in
/-- The locks that a mapped word acquires are mapped locks. -/
theorem exists_of_mem_alph_map {e : L → M} :
    ∀ {u : List (Op L)} {m : M}, m ∈ alph (u.map (Op.map e)) → ∃ a, e a = m
  | [], _, h => by simp [alph] at h
  | .acquire l :: u, m, h => by
    simp only [List.map_cons, Op.map, alph, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact ⟨l, rfl⟩
    · exact exists_of_mem_alph_map h
  | .release l :: u, m, h => by
    simp only [List.map_cons, Op.map, alph] at h
    exact exists_of_mem_alph_map h

end Held

/-! ## Steps and prefixes -/

section Steps

variable [DecidableEq L] [DecidableEq Θ]

/-- A step consumes the first operation of the moving thread. -/
theorem step_program_eq {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    ∃ op, s.program k = op :: t.program k := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
  · exact ⟨.acquire l, by simp [hk]⟩
  · exact ⟨.release l, by simp [hk]⟩

omit [DecidableEq Θ] in
/-- A thread holds the held set of its executed prefix, for any way to name it. -/
theorem holder_iff_of_prefix {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) {i : Θ}
    {u : List (Op L)} (h : P i = u ++ s.program i) (l : L) :
    s.holder l = some i ↔ l ∈ held u := by
  obtain ⟨u', hP, hH⟩ := hs i
  obtain rfl : u' = u := List.append_cancel_right (hP.symm.trans h)
  exact hH l

end Steps

/-! ## The window pull-back -/

/-- Windows pull back. In a reachable state of `Q`, let the executed prefix of each
thread `c k` end with the mapped prefix `u k` of the word of role `r k`. Then `P`
reaches the state where each role `r k` has executed `u k` and the other roles are at
the root. -/
theorem reach_window [DecidableEq L] [DecidableEq M] [DecidableEq ι] [DecidableEq Θ]
    {Q : Θ → List (Op M)} {P : ι → List (Op L)} {e : L → M} (he : Function.Injective e)
    (wf : WF P) {r : κ → ι} (hr : Function.Injective r) {c : κ → Θ}
    (hc : Function.Injective c) {s : State M Θ} (hs : system.Reach (root Q) s) :
    ∀ u : κ → List (Op L),
      (∀ k, ∃ pre v, Q (c k) = pre ++ (u k).map (Op.map e) ++ s.program (c k) ∧
        P (r k) = u k ++ v) →
      ∃ σ, system.Reach (root P) σ ∧ (∀ k, P (r k) = u k ++ σ.program (r k)) ∧
        ∀ i, (∀ k, r k ≠ i) → σ.program i = P i := by
  classical
  induction hs with
  | refl =>
    intro u hu
    refine ⟨root P, .refl _ _, fun k => ?_, fun i _ => rfl⟩
    obtain ⟨pre, v, hQ, hP⟩ := hu k
    have hnil : u k = [] := by
      have h := List.append_left_eq_self.mp hQ.symm
      simpa using (List.append_eq_nil_iff.mp h).2
    simp [hnil, root]
  | @tail s' s hs' hm ih =>
    obtain ⟨m, hm⟩ := hm
    intro u hu
    have hT' := tracks_of_reach hs'
    by_cases hmov : ∃ k₀, c k₀ = m
    swap
    · -- No window thread moves.
      refine ih u fun k => ?_
      obtain ⟨pre, v, hQ, hP⟩ := hu k
      refine ⟨pre, v, ?_, hP⟩
      rw [← step_program_ne hm fun h => hmov ⟨k, h⟩]
      exact hQ
    obtain ⟨k₀, rfl⟩ := hmov
    obtain ⟨op', hop'⟩ := step_program_eq hm
    have hothers : ∀ k, k ≠ k₀ → s.program (c k) = s'.program (c k) := fun k hk =>
      step_program_ne hm fun h => hk (hc h)
    obtain ⟨pre, v, hQ, hP⟩ := hu k₀
    obtain ⟨x, hx, -⟩ := hT' (c k₀)
    rcases List.eq_nil_or_concat (u k₀) with hnil | ⟨w, op, hw⟩
    · -- The thread moves before its window opens.
      refine ih u fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        exact ⟨x, v, by simpa [hnil] using hx, hP⟩
      · obtain ⟨pre', v', hQ', hP'⟩ := hu k
        exact ⟨pre', v', by rw [← hothers k hk]; exact hQ', hP'⟩
    -- The thread moves inside its window: the step is the last operation of `u k₀`.
    have hcut : x = pre ++ w.map (Op.map e) ∧ op' = op.map e := by
      have h : (x ++ [op']) ++ s.program (c k₀) =
          (pre ++ w.map (Op.map e) ++ [op.map e]) ++ s.program (c k₀) := by
        rw [List.append_assoc, List.singleton_append, ← hop', ← hx, hQ, hw]
        simp
      have h' := List.append_inj' (List.append_cancel_right h) rfl
      exact ⟨h'.1, by simpa using h'.2⟩
    obtain ⟨rfl, rfl⟩ := hcut
    have hu' : ∀ k, ∃ pre v, Q (c k) =
        pre ++ (Function.update u k₀ w k).map (Op.map e) ++ s'.program (c k) ∧
          P (r k) = Function.update u k₀ w k ++ v := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        exact ⟨pre, op :: v, by simpa [hop'] using hx, by simp [hP, hw]⟩
      · obtain ⟨pre', v', hQ', hP'⟩ := hu k
        exact ⟨pre', v', by rw [Function.update_of_ne hk, ← hothers k hk]; exact hQ',
          by rw [Function.update_of_ne hk]; exact hP'⟩
    obtain ⟨σ', hσ', hpos, hidle⟩ := ih (Function.update u k₀ w) hu'
    have hTσ := tracks_of_reach hσ'
    have hpos₀ : P (r k₀) = w ++ σ'.program (r k₀) := by simpa using hpos k₀
    have hprog₀ : σ'.program (r k₀) = op :: v :=
      List.append_cancel_left (hpos₀.symm.trans (by rw [hP, hw]; simp))
    have hstep : ∃ σ, system.step σ' (r k₀) σ ∧
        σ.program = Function.update σ'.program (r k₀) v := by
      cases op with
      | acquire a =>
        have hfree' : s'.holder (e a) = none := by
          rcases fire_eq_some_iff.mp hm with ⟨l, rest, hk, hl, -⟩ | ⟨l, rest, hk, -, -⟩
          · rw [hop', Op.map, List.cons.injEq, Op.acquire.injEq] at hk
            rw [hk.1]
            exact hl
          · rw [hop', Op.map] at hk
            cases hk
        have hfree : σ'.holder a = none := by
          cases hh : σ'.holder a with
          | none => rfl
          | some j =>
            exfalso
            by_cases hj : ∃ k, r k = j
            · obtain ⟨k, rfl⟩ := hj
              have ha := (holder_iff_of_prefix hTσ (hpos k) a).mp hh
              obtain ⟨pre', v', hQ', -⟩ := hu' k
              have hown : s'.holder (e a) = some (c k) := by
                refine (holder_iff_of_prefix hT' hQ' (e a)).mpr ?_
                rw [held_cat]
                exact image_held_subset he _ _ (Finset.mem_image_of_mem e ha)
              rw [hfree'] at hown
              cases hown
            · exact hTσ.not_holder_of_start (hidle j fun k hk => hj ⟨k, hk⟩) a hh
        exact ⟨_, fire_eq_some_iff.mpr (Or.inl ⟨a, v, hprog₀, hfree, rfl⟩), rfl⟩
      | release a =>
        have hheld : σ'.holder a = some (r k₀) :=
          (holder_iff_of_prefix hTσ hpos₀ a).mpr (wf (r k₀) w a v (by rw [hP, hw]; simp))
        exact ⟨_, fire_eq_some_iff.mpr (Or.inr ⟨a, v, hprog₀, hheld, rfl⟩), rfl⟩
    obtain ⟨σ, hstep, hσprog⟩ := hstep
    refine ⟨σ, hσ'.tail hstep, fun k => ?_, fun i hi => ?_⟩
    · by_cases hk : k = k₀
      · subst hk
        simp [hσprog, hP]
      · rw [hσprog, Function.update_of_ne fun h => hk (hr h)]
        simpa [Function.update_of_ne hk] using hpos k
    · rw [hσprog, Function.update_of_ne fun h => hi k₀ h.symm]
      exact hidle i hi

/-! ## The embedding push-forward -/

/-- Embedded words run. In a state `s`, let each thread `c i` be at the mapped word of
`i` followed by a tail, with every mapped lock free. Then each run of `P` is a run from
`s`: positions and holders agree through `c` and `e`, and nothing else changes. -/
theorem reach_embed [DecidableEq L] [DecidableEq M] [DecidableEq ι] [DecidableEq Θ]
    {P : ι → List (Op L)} {e : L → M} (he : Function.Injective e) {c : ι → Θ}
    (hc : Function.Injective c) {s : State M Θ} (tl : ι → List (Op M))
    (hprog : ∀ i, s.program (c i) = (P i).map (Op.map e) ++ tl i)
    (hfree : ∀ a, s.holder (e a) = none) {σ : State L ι} (hσ : system.Reach (root P) σ) :
    ∃ t, system.Reach s t ∧
      (∀ i, t.program (c i) = (σ.program i).map (Op.map e) ++ tl i) ∧
      (∀ a, t.holder (e a) = (σ.holder a).map c) ∧
      (∀ x, (∀ i, c i ≠ x) → t.program x = s.program x) ∧
      ∀ m, (∀ a, e a ≠ m) → t.holder m = s.holder m := by
  induction hσ with
  | refl => exact ⟨s, .refl _ _, hprog, fun a => by simp [root, hfree], fun _ _ => rfl,
      fun _ _ => rfl⟩
  | @tail σ' σ _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    obtain ⟨t', ht', hp, hh, hx, hl⟩ := ih
    rcases fire_eq_some_iff.mp hk with ⟨a, rest, hprogk, hfreea, rfl⟩ |
      ⟨a, rest, hprogk, hheld, rfl⟩
    · refine ⟨⟨Function.update t'.program (c k) (rest.map (Op.map e) ++ tl k),
          Function.update t'.holder (e a) (some (c k))⟩,
        ht'.tail (fire_eq_some_iff.mpr (Or.inl ⟨e a, _, by rw [hp, hprogk]; rfl,
          by rw [hh, hfreea]; rfl, rfl⟩)), fun i => ?_, fun b => ?_, fun x hne => ?_,
        fun m hne => ?_⟩
      · by_cases hi : i = k
        · subst hi
          simp
        · simp [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (hc h)), hp]
      · by_cases hb : b = a
        · subst hb
          simp
        · simp [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (he h)), hh]
      · simp [Function.update_of_ne (hne k).symm, hx x hne]
      · simp [Function.update_of_ne (hne a).symm, hl m hne]
    · refine ⟨⟨Function.update t'.program (c k) (rest.map (Op.map e) ++ tl k),
          Function.update t'.holder (e a) none⟩,
        ht'.tail (fire_eq_some_iff.mpr (Or.inr ⟨e a, _, by rw [hp, hprogk]; rfl,
          by rw [hh, hheld]; rfl, rfl⟩)), fun i => ?_, fun b => ?_, fun x hne => ?_,
        fun m hne => ?_⟩
      · by_cases hi : i = k
        · subst hi
          simp
        · simp [Function.update_of_ne hi, Function.update_of_ne (fun h => hi (hc h)), hp]
      · by_cases hb : b = a
        · subst hb
          simp
        · simp [Function.update_of_ne hb, Function.update_of_ne (fun h => hb (he h)), hh]
      · simp [Function.update_of_ne (hne k).symm, hx x hne]
      · simp [Function.update_of_ne (hne a).symm, hl m hne]

/-- A wait-for edge of the source is a wait-for edge of the embedded state. -/
theorem waitsFor_embed {e : L → M} {c : ι → Θ} {σ : State L ι} {t : State M Θ}
    (tl : ι → List (Op M))
    (hp : ∀ i, t.program (c i) = (σ.program i).map (Op.map e) ++ tl i)
    (hh : ∀ a, t.holder (e a) = (σ.holder a).map c) {i j : ι} (h : WaitsFor σ i j) :
    WaitsFor t (c i) (c j) := by
  obtain ⟨l, rest, hi, hl⟩ := h
  exact ⟨e l, rest.map (Op.map e) ++ tl i, by rw [hp, hi]; rfl, by rw [hh, hl]; rfl⟩

/-! ## Solo runs -/

/-- One thread runs `x` alone. The locks that `x` acquires are free and each release
is of a lock that the run holds. The run completes with the held set of `x`, or it
stops at an acquire of a lock that the thread holds. -/
theorem reach_solo [DecidableEq L] [DecidableEq Θ] {k : Θ} (x : List (Op L)) :
    ∀ (y : List (Op L)) {s : State L Θ}, s.program k = x ++ y →
      (∀ l ∈ alph x, s.holder l = none) →
      (∀ u l v, x = u ++ .release l :: v → l ∈ held u) →
      ∃ t, system.Reach s t ∧ (WaitsFor t k k ∨
        (t.program = Function.update s.program k y ∧
          ∀ l, t.holder l = if l ∈ held x then some k else s.holder l)) := by
  induction x using List.reverseRecOn with
  | nil =>
    intro y s hk _ _
    refine ⟨s, .refl _ _, .inr ⟨?_, fun l => by simp [held]⟩⟩
    rw [List.nil_append] at hk
    rw [← hk, Function.update_eq_self]
  | append_singleton x op ih =>
    intro y s hk hfree hrel
    obtain ⟨t', ht', h⟩ := ih (op :: y) (by simpa using hk)
      (fun l hl => hfree l (by rw [alph_append]; exact Finset.mem_union_left _ hl))
      (fun u l v hx => hrel u l (v ++ [op]) (by rw [hx]; simp))
    rcases h with hself | ⟨hprog, hhold⟩
    · exact ⟨t', ht', .inl hself⟩
    have hk' : t'.program k = op :: y := by rw [hprog]; simp
    cases op with
    | acquire l =>
      by_cases hl : l ∈ held x
      · exact ⟨t', ht', .inl ⟨l, y, hk', by rw [hhold, if_pos hl]⟩⟩
      · have hfreel : t'.holder l = none := by
          rw [hhold, if_neg hl]
          exact hfree l (by rw [alph_append]; simp [alph])
        refine ⟨_, ht'.tail (fire_eq_some_iff.mpr (Or.inl ⟨l, y, hk', hfreel, rfl⟩)),
          .inr ⟨by simp [hprog], fun l' => ?_⟩⟩
        rw [held_append]
        by_cases hl' : l' = l
        · subst hl'
          simp [record]
        · simp [record, hl', hhold]
    | release l =>
      have hl : l ∈ held x := hrel x l [] rfl
      have hheld : t'.holder l = some k := by rw [hhold, if_pos hl]
      refine ⟨_, ht'.tail (fire_eq_some_iff.mpr (Or.inr ⟨l, y, hk', hheld, rfl⟩)),
        .inr ⟨by simp [hprog], fun l' => ?_⟩⟩
      rw [held_append]
      by_cases hl' : l' = l
      · subst hl'
        simp only [Function.update_self, record, Finset.mem_erase, ne_eq, not_true_eq_false,
          false_and, if_false]
        exact (hfree l' (by
          rw [alph_append]
          exact Finset.mem_union_left _ (held_subset_alph x hl))).symm
      · simp [record, hl', hhold]

end Minerva.Process.Deadlock.Splice

/-- info: 'Minerva.Process.Deadlock.Splice.record_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.record_mono

/-- info: 'Minerva.Process.Deadlock.Splice.foldl_record_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.foldl_record_mono

/-- info: 'Minerva.Process.Deadlock.Splice.held_cat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.held_cat

/-- info: 'Minerva.Process.Deadlock.Splice.record_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.record_map

/-- info: 'Minerva.Process.Deadlock.Splice.foldl_record_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.foldl_record_map

/-- info: 'Minerva.Process.Deadlock.Splice.held_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.held_map

/-- info: 'Minerva.Process.Deadlock.Splice.image_held_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.image_held_subset

/-- info: 'Minerva.Process.Deadlock.Splice.exists_of_mem_alph_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.exists_of_mem_alph_map

/-- info: 'Minerva.Process.Deadlock.Splice.step_program_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.step_program_eq

/-- info: 'Minerva.Process.Deadlock.Splice.holder_iff_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.holder_iff_of_prefix

/-- info: 'Minerva.Process.Deadlock.Splice.reach_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.reach_window

/-- info: 'Minerva.Process.Deadlock.Splice.reach_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.reach_embed

/-- info: 'Minerva.Process.Deadlock.Splice.waitsFor_embed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.waitsFor_embed

/-- info: 'Minerva.Process.Deadlock.Splice.reach_solo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Splice.reach_solo
