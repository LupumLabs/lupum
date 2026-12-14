import Minerva.Process.Deadlock.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Finite mutex and one-use join scripts

All threads are present at the root. A join waits for its target's remaining
program to be empty and consumes that target's completion once. Mutex holders
and consumed completions are tracked independently. These are closed model
semantics, not a reading of Rust source or a model of spawning or unwinding.
-/

namespace Minerva.Process.Deadlock.Join

open MinervaOrder.Spine

variable {L Θ : Type*}

inductive Op (L Θ : Type*)
  | acquire (lock : L)
  | release (lock : L)
  | join (target : Θ)
  deriving DecidableEq

structure State (L Θ : Type*) where
  program : Θ → List (Op L Θ)
  holder : L → Option Θ
  joined : Θ → Bool

def root (P : Θ → List (Op L Θ)) : State L Θ :=
  ⟨P, fun _ => none, fun _ => false⟩

/-- All script work is done; an unconsumed completion is not unfinished work. -/
def Final (s : State L Θ) : Prop := ∀ i, s.program i = []

/-- A consumed completion belongs to a finished thread. -/
def JoinedFinished (s : State L Θ) : Prop :=
  ∀ j, s.joined j = true → s.program j = []

/-- A lock wait names its holder; a join wait names an unfinished target. -/
def WaitsFor (s : State L Θ) (i j : Θ) : Prop :=
  (∃ l rest, s.program i = .acquire l :: rest ∧ s.holder l = some j) ∨
    (∃ rest, s.program i = .join j :: rest ∧ s.program j ≠ [])

def WaitCycle (s : State L Θ) : Prop :=
  ∃ j, Relation.TransGen (WaitsFor s) j j

def join_targets : List (Op L Θ) → List Θ
  | [] => []
  | .acquire _ :: rest | .release _ :: rest => join_targets rest
  | .join j :: rest => j :: join_targets rest

/-- Every completion has at most one consuming occurrence in the entire family. -/
def JoinLinear (P : Θ → List (Op L Θ)) : Prop :=
  (∀ i, (join_targets (P i)).Nodup) ∧
    ∀ i j, i ≠ j → (join_targets (P i)).Disjoint (join_targets (P j))

section Rule

variable [DecidableEq L] [DecidableEq Θ]

instance instDecidableJoinLinear [Fintype Θ] (P : Θ → List (Op L Θ)) :
    Decidable (JoinLinear P) := by
  unfold JoinLinear List.Disjoint
  infer_instance

/-- A spent completion refuses another join even for scripts rejected by `JoinLinear`. -/
def fire (s : State L Θ) (i : Θ) : Option (State L Θ) :=
  match s.program i with
  | [] => none
  | .acquire l :: rest =>
      if s.holder l = none then
        some ⟨Function.update s.program i rest, Function.update s.holder l (some i), s.joined⟩
      else none
  | .release l :: rest =>
      if s.holder l = some i then
        some ⟨Function.update s.program i rest, Function.update s.holder l none, s.joined⟩
      else none
  | .join j :: rest =>
      if s.program j = [] ∧ s.joined j = false then
        some ⟨Function.update s.program i rest, s.holder, Function.update s.joined j true⟩
      else none

def system : LTS (State L Θ) Θ := ⟨fun s i t => fire s i = some t⟩

def run (s : State L Θ) : List Θ → Option (State L Θ)
  | [] => some s
  | i :: w => (fire s i).bind fun t => run t w

def record (H : Finset L) : Op L Θ → Finset L
  | .acquire l => insert l H
  | .release l => H.erase l
  | .join _ => H

def held (u : List (Op L Θ)) : Finset L := u.foldl record ∅

def WF (P : Θ → List (Op L Θ)) : Prop :=
  ∀ i u l v, P i = u ++ .release l :: v → l ∈ held u

def Balanced (P : Θ → List (Op L Θ)) : Prop := ∀ i, held (P i) = ∅

/-- This constrains mutex acquires only; it does not constrain join waits. -/
def Ordered (lt : L → L → Prop) (P : Θ → List (Op L Θ)) : Prop :=
  ∀ i u l v, P i = u ++ .acquire l :: v → ∀ m ∈ held u, lt m l

def Along (ok : Finset L → Op L Θ → Prop) : Finset L → List (Op L Θ) → Prop
  | _, [] => True
  | H, op :: rest => ok H op ∧ Along ok (record H op) rest

instance instDecidableAlong (ok : Finset L → Op L Θ → Prop) [∀ H op, Decidable (ok H op)] :
    ∀ H w, Decidable (Along ok H w)
  | _, [] => isTrue trivial
  | H, op :: rest =>
    haveI := instDecidableAlong ok (record H op) rest
    inferInstanceAs (Decidable (ok H op ∧ Along ok (record H op) rest))

def releaseOk (H : Finset L) : Op L Θ → Prop
  | .release l => l ∈ H
  | _ => True

def acquireOk (lt : L → L → Prop) (H : Finset L) : Op L Θ → Prop
  | .acquire l => ∀ m ∈ H, lt m l
  | _ => True

instance (H : Finset L) (op : Op L Θ) : Decidable (releaseOk H op) := by
  cases op <;> unfold releaseOk <;> infer_instance

instance (lt : L → L → Prop) [DecidableRel lt] (H : Finset L) (op : Op L Θ) :
    Decidable (acquireOk lt H op) := by
  cases op <;> unfold acquireOk <;> infer_instance

/-- The executed prefixes account for mutex ownership and every spent completion. -/
structure Tracks (P : Θ → List (Op L Θ)) (s : State L Θ) : Prop where
  program : ∀ i, ∃ u, P i = u ++ s.program i ∧ ∀ l, s.holder l = some i ↔ l ∈ held u
  joined : ∀ j, s.joined j = true ↔ ∃ i u, P i = u ++ s.program i ∧ .join j ∈ u

omit [DecidableEq Θ] in
theorem along_iff (ok : Finset L → Op L Θ → Prop) :
    ∀ H w, Along ok H w ↔ ∀ u op v, w = u ++ op :: v → ok (u.foldl record H) op
  | _, [] => by simp [Along]
  | H, op :: rest => by
    rw [Along, along_iff ok (record H op) rest]
    constructor
    · rintro ⟨hop, hrest⟩ u op' v h
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hop
      | cons x u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hrest u op' v rfl
    · intro h
      exact ⟨h [] op rest rfl, fun u op' v hr => h (op :: u) op' v (by rw [hr]; rfl)⟩

omit [DecidableEq Θ] in
theorem wf_iff (P : Θ → List (Op L Θ)) : WF P ↔ ∀ i, Along releaseOk ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u op v hP
    cases op with
    | acquire _ => trivial
    | release l => exact h i u l v hP
    | join _ => trivial
  · intro h i u l v hP
    exact h i u (.release l) v hP

omit [DecidableEq Θ] in
theorem ordered_iff (lt : L → L → Prop) (P : Θ → List (Op L Θ)) :
    Ordered lt P ↔ ∀ i, Along (acquireOk lt) ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u op v hP
    cases op with
    | acquire l => exact h i u l v hP
    | release _ => trivial
    | join _ => trivial
  · intro h i u l v hP
    exact h i u (.acquire l) v hP

theorem fire_eq_some_iff {s t : State L Θ} {i : Θ} :
    fire s i = some t ↔
      (∃ l rest, s.program i = .acquire l :: rest ∧ s.holder l = none ∧
        t = ⟨Function.update s.program i rest, Function.update s.holder l (some i), s.joined⟩) ∨
      (∃ l rest, s.program i = .release l :: rest ∧ s.holder l = some i ∧
        t = ⟨Function.update s.program i rest, Function.update s.holder l none, s.joined⟩) ∨
      (∃ j rest, s.program i = .join j :: rest ∧ s.program j = [] ∧ s.joined j = false ∧
        t = ⟨Function.update s.program i rest, s.holder, Function.update s.joined j true⟩) := by
  unfold fire
  split
  · rename_i h
    simp [h]
  · rename_i l rest h
    by_cases hl : s.holder l = none
    · simp only [hl, if_true, Option.some.injEq, h, List.cons.injEq, Op.acquire.injEq,
        reduceCtorEq, false_and, exists_false, or_false]
      constructor
      · rintro rfl
        exact ⟨l, rest, ⟨rfl, rfl⟩, hl, rfl⟩
      · rintro ⟨l', rest', ⟨rfl, rfl⟩, -, rfl⟩
        rfl
    · simp [hl, h]
  · rename_i l rest h
    by_cases hl : s.holder l = some i
    · simp only [hl, if_true, Option.some.injEq, h, List.cons.injEq, Op.release.injEq,
        reduceCtorEq, false_and, exists_false, false_or, or_false]
      constructor
      · rintro rfl
        exact ⟨l, rest, ⟨rfl, rfl⟩, hl, rfl⟩
      · rintro ⟨l', rest', ⟨rfl, rfl⟩, -, rfl⟩
        rfl
    · simp [hl, h]
  · rename_i j rest h
    by_cases hj : s.program j = [] ∧ s.joined j = false
    · simp only [hj.1, hj.2, and_self, if_true, Option.some.injEq, h, List.cons.injEq, Op.join.injEq,
        reduceCtorEq, false_and, exists_false, false_or]
      constructor
      · rintro rfl
        exact ⟨j, rest, ⟨rfl, rfl⟩, hj.1, hj.2, rfl⟩
      · rintro ⟨j', rest', ⟨rfl, rfl⟩, -, -, rfl⟩
        rfl
    · simp only [hj, if_false, h, List.cons.injEq, reduceCtorEq, false_and,
        exists_false, false_or, Op.join.injEq]
      constructor
      · intro hfalse; cases hfalse
      · rintro ⟨j', rest', ⟨rfl, rfl⟩, hdone, hready, -⟩
        exact hj ⟨hdone, hready⟩

theorem terminal_iff (s : State L Θ) : system.Terminal s ↔ ∀ i, fire s i = none := by
  simp only [LTS.Terminal, system, Option.eq_none_iff_forall_ne_some]

omit [DecidableEq L] [DecidableEq Θ] in
theorem joinedFinished_root (P : Θ → List (Op L Θ)) : JoinedFinished (root P) := by
  simp [JoinedFinished, root]

theorem JoinedFinished.step {s t : State L Θ} {i : Θ} (hs : JoinedFinished s)
    (h : system.step s i t) : JoinedFinished t := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hprog, -, rfl⟩ |
    ⟨l, rest, hprog, -, rfl⟩ | ⟨j, rest, hprog, hdone, -, rfl⟩
  · intro j hj
    have hji : j ≠ i := by
      intro heq
      subst j
      have := hs i hj
      simp [hprog] at this
    simpa [hji] using hs j hj
  · intro j hj
    have hji : j ≠ i := by
      intro heq
      subst j
      have := hs i hj
      simp [hprog] at this
    simpa [hji] using hs j hj
  · intro k hk
    have hji : j ≠ i := by
      intro heq
      subst j
      simp [hprog] at hdone
    by_cases hkj : k = j
    · subst k
      simpa [hji] using hdone
    · have hjk : s.joined k = true := by simpa [hkj] using hk
      have hki : k ≠ i := by
        intro heq
        subst k
        have := hs i hjk
        simp [hprog] at this
      simpa [hki] using hs k hjk

theorem joinedFinished_reach {P : Θ → List (Op L Θ)} {s : State L Θ}
    (h : system.Reach (root P) s) : JoinedFinished s := by
  induction h with
  | refl => exact joinedFinished_root P
  | tail _ hm ih => obtain ⟨i, hi⟩ := hm; exact ih.step hi

theorem run_path {s t : State L Θ} {w : List Θ} (h : run s w = some t) : system.Path w s t := by
  induction w generalizing s with
  | nil => cases h; exact .nil _
  | cons i w ih =>
    cases hs : fire s i with
    | none => simp [run, hs] at h
    | some u =>
      simp only [run, hs, Option.bind_some] at h
      exact .cons hs (ih h)

omit [DecidableEq Θ] in
theorem held_append (u : List (Op L Θ)) (op : Op L Θ) :
    held (u ++ [op]) = record (held u) op := by simp [held]

omit [DecidableEq L] [DecidableEq Θ] in
private theorem join_targets_append (u v : List (Op L Θ)) :
    join_targets (u ++ v) = join_targets u ++ join_targets v := by
  induction u with
  | nil => rfl
  | cons op u ih => cases op <;> simp [join_targets, ih]

omit [DecidableEq L] [DecidableEq Θ] in
private theorem mem_join_targets (j : Θ) (u : List (Op L Θ)) :
    j ∈ join_targets u ↔ .join j ∈ u := by
  induction u with
  | nil => simp [join_targets]
  | cons op u ih => cases op <;> simp [join_targets, ih]

omit [DecidableEq Θ] in
theorem tracks_root (P : Θ → List (Op L Θ)) : Tracks P (root P) := by
  constructor
  · intro i
    refine ⟨[], rfl, fun l => ?_⟩
    simp [root, held]
  · intro j
    simp only [root, Bool.false_eq_true, false_iff]
    rintro ⟨i, u, hP, hj⟩
    have hlen := congrArg List.length hP
    simp only [List.length_append] at hlen
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hj

private theorem joined_prefix_update {P : Θ → List (Op L Θ)} {s : State L Θ}
    (hs : Tracks P s) {i : Θ} {op : Op L Θ} {rest : List (Op L Θ)}
    (hi : s.program i = op :: rest) (j : Θ) :
    (∃ k u, P k = u ++ Function.update s.program i rest k ∧ .join j ∈ u) ↔
      (∃ k u, P k = u ++ s.program k ∧ .join j ∈ u) ∨ op = .join j := by
  obtain ⟨doneOps, hP, -⟩ := hs.program i
  have hPi : P i = (doneOps ++ [op]) ++ rest := by simp [hP, hi]
  constructor
  · rintro ⟨k, u, hk, hu⟩
    by_cases hki : k = i
    · subst k
      simp only [Function.update_self] at hk
      have heq : u = doneOps ++ [op] := List.append_cancel_right (hk.symm.trans hPi)
      rw [heq, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | hu
      · exact Or.inl ⟨i, doneOps, hP, hu⟩
      · exact Or.inr hu.symm
    · exact Or.inl ⟨k, u, by simpa [hki] using hk, hu⟩
  · rintro (⟨k, u, hk, hu⟩ | rfl)
    · by_cases hki : k = i
      · subst k
        have heq : u = doneOps := List.append_cancel_right (hk.symm.trans hP)
        subst u
        exact ⟨i, doneOps ++ [op], by simpa using hPi, List.mem_append_left _ hu⟩
      · exact ⟨k, u, by simpa [hki] using hk, hu⟩
    · exact ⟨i, doneOps ++ [.join j], by simpa using hPi, by simp⟩

theorem Tracks.step {P : Θ → List (Op L Θ)} {s t : State L Θ} {i : Θ} (hs : Tracks P s)
    (h : system.step s i t) : Tracks P t := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hprog, hfree, rfl⟩ |
    ⟨l, rest, hprog, hheld, rfl⟩ | ⟨target, rest, hprog, -, -, rfl⟩
  · constructor
    · intro j
      obtain ⟨u, hP, hH⟩ := hs.program j
      by_cases hj : j = i
      · subst j
        refine ⟨u ++ [.acquire l], by simp [hP, hprog], fun m => ?_⟩
        by_cases hm : m = l
        · subst m; simp [held_append, record]
        · simp [held_append, record, hm, hH m]
      · refine ⟨u, by simpa [hj] using hP, fun m => ?_⟩
        by_cases hm : m = l
        · subst hm
          have hnot : m ∉ held u := fun hmem => by simp [(hH m).mpr hmem] at hfree
          simp [Ne.symm hj, hnot]
        · simp [hm, hH m]
    · intro j
      rw [joined_prefix_update hs hprog j]
      simpa using hs.joined j
  · constructor
    · intro j
      obtain ⟨u, hP, hH⟩ := hs.program j
      by_cases hj : j = i
      · subst j
        refine ⟨u ++ [.release l], by simp [hP, hprog], fun m => ?_⟩
        by_cases hm : m = l
        · subst m; simp [held_append, record]
        · simp [held_append, record, hm, hH m]
      · refine ⟨u, by simpa [hj] using hP, fun m => ?_⟩
        by_cases hm : m = l
        · subst hm
          have hnot : m ∉ held u := fun hmem => by
            have := (hH m).mpr hmem
            rw [hheld] at this
            exact hj (Option.some.inj this).symm
          simp [hnot]
        · simp [hm, hH m]
    · intro j
      rw [joined_prefix_update hs hprog j]
      simpa using hs.joined j
  · constructor
    · intro j
      obtain ⟨u, hP, hH⟩ := hs.program j
      by_cases hj : j = i
      · subst j
        exact ⟨u ++ [.join target], by simp [hP, hprog], by simpa [held_append, record] using hH⟩
      · exact ⟨u, by simpa [hj] using hP, hH⟩
    · intro j
      rw [joined_prefix_update hs hprog j]
      by_cases hj : j = target
      · subst j; simp
      · simp [hj, hs.joined j, Ne.symm hj]

theorem tracks_of_reach {P : Θ → List (Op L Θ)} {s : State L Θ}
    (h : system.Reach (root P) s) : Tracks P s := by
  induction h with
  | refl => exact tracks_root P
  | tail _ hm ih => obtain ⟨i, hi⟩ := hm; exact ih.step hi

/-- A linear script's next join cannot have consumed that completion already. -/
theorem Tracks.no_joined_of_head {P : Θ → List (Op L Θ)} (lin : JoinLinear P)
    {s : State L Θ} (hs : Tracks P s) {i j : Θ} {rest : List (Op L Θ)}
    (hi : s.program i = .join j :: rest) : s.joined j = false := by
  cases hjoined : s.joined j with
  | false => rfl
  | true =>
    obtain ⟨k, doneOps, hk, hj⟩ := (hs.joined j).mp hjoined
    obtain ⟨u, hu, -⟩ := hs.program i
    have hcurrent : j ∈ join_targets (P i) := by simp [hu, hi, join_targets_append, join_targets]
    have hpast : j ∈ join_targets (P k) := by
      rw [hk, join_targets_append]
      exact List.mem_append_left _ ((mem_join_targets j doneOps).mpr hj)
    by_cases hki : k = i
    · subst k
      have heq : doneOps = u := List.append_cancel_right (hk.symm.trans hu)
      subst doneOps
      have unique := lin.1 i
      rw [hu, hi, join_targets_append] at unique
      have disjoint := (List.nodup_append.mp unique).2.2
      exact False.elim (disjoint j ((mem_join_targets j u).mpr hj) j (by simp [join_targets]) rfl)
    · exact False.elim (lin.2 k i hki hpast hcurrent)

/-! ## Mixed waits and terminal diagnosis -/

theorem Tracks.waits {P : Θ → List (Op L Θ)} (wf : WF P) (lin : JoinLinear P)
    {s : State L Θ} (hs : Tracks P s) (hterm : system.Terminal s) {i : Θ}
    (hi : s.program i ≠ []) : ∃ j, WaitsFor s i j := by
  rw [terminal_iff] at hterm
  obtain ⟨u, hP, hH⟩ := hs.program i
  cases hprog : s.program i with
  | nil => exact absurd hprog hi
  | cons op rest =>
    cases op with
    | acquire l =>
      cases hl : s.holder l with
      | none =>
        have := hterm i
        rw [fire_eq_some_iff.mpr (Or.inl ⟨l, rest, hprog, hl, rfl⟩)] at this
        cases this
      | some j => exact ⟨j, Or.inl ⟨l, rest, hprog, hl⟩⟩
    | release l =>
      have hl := (hH l).mpr (wf i u l rest (hprog ▸ hP))
      have := hterm i
      rw [fire_eq_some_iff.mpr (Or.inr (Or.inl ⟨l, rest, hprog, hl, rfl⟩))] at this
      cases this
    | join j =>
      have hj := hs.no_joined_of_head lin hprog
      by_cases hdone : s.program j = []
      · have := hterm i
        rw [fire_eq_some_iff.mpr (Or.inr (Or.inr ⟨j, rest, hprog, hdone, hj, rfl⟩))] at this
        cases this
      · exact ⟨j, Or.inr ⟨rest, hprog, hdone⟩⟩

/-- Following mixed waits reaches a cycle or a finished mutex holder. -/
theorem terminal_cycle_or_leak [Finite Θ] {P : Θ → List (Op L Θ)} (wf : WF P)
    (lin : JoinLinear P) {s : State L Θ} (hreach : system.Reach (root P) s)
    (hterm : system.Terminal s) {i : Θ} (hi : s.program i ≠ []) :
    (∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧ Relation.TransGen (WaitsFor s) j j) ∨
      ∃ j, Relation.TransGen (WaitsFor s) i j ∧ s.program j = [] := by
  have hs := tracks_of_reach hreach
  by_cases hcyc : ∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧
      Relation.TransGen (WaitsFor s) j j
  · exact Or.inl hcyc
  right
  let r : Θ → Θ → Prop := fun a b =>
    Relation.ReflTransGen (WaitsFor s) i b ∧ Relation.TransGen (WaitsFor s) b a
  haveI : IsTrans Θ r := ⟨fun _ _ _ hab hbc => ⟨hbc.1, hbc.2.trans hab.2⟩⟩
  haveI : Std.Irrefl r := ⟨fun a ha => hcyc ⟨a, ha.1, ha.2⟩⟩
  have key : ∀ k, Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ [] →
      ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = [] := by
    intro k
    refine (Finite.wellFounded_of_trans_of_irrefl r).induction (C := fun k =>
      Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ [] →
        ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = []) k ?_
    intro k ih hik hk
    obtain ⟨j, hkj⟩ := hs.waits wf lin hterm hk
    by_cases hj : s.program j = []
    · exact ⟨j, .single hkj, hj⟩
    · obtain ⟨j', hjj', hj'⟩ := ih j ⟨hik, .single hkj⟩ (hik.tail hkj) hj
      exact ⟨j', .head hkj hjj', hj'⟩
  exact key i .refl hi

omit [DecidableEq Θ] in
theorem Tracks.not_holder_of_finished {P : Θ → List (Op L Θ)} (bal : Balanced P)
    {s : State L Θ} (hs : Tracks P s) {j : Θ} (hj : s.program j = []) (l : L) :
    s.holder l ≠ some j := by
  obtain ⟨u, hP, hH⟩ := hs.program j
  intro hl
  have hmem := (hH l).mp hl
  rw [hj, List.append_nil] at hP
  rw [← hP, bal j] at hmem
  simp at hmem

theorem terminal_cycle [Finite Θ] {P : Θ → List (Op L Θ)} (wf : WF P)
    (bal : Balanced P) (lin : JoinLinear P) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hterm : system.Terminal s) {i : Θ}
    (hi : s.program i ≠ []) :
    ∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧ Relation.TransGen (WaitsFor s) j j := by
  rcases terminal_cycle_or_leak wf lin hreach hterm hi with h | ⟨j, hij, hj⟩
  · exact h
  · obtain ⟨k, -, hkj⟩ := Relation.TransGen.tail'_iff.mp hij
    rcases hkj with ⟨l, -, -, hl⟩ | ⟨-, -, hnot⟩
    · exact absurd hl ((tracks_of_reach hreach).not_holder_of_finished bal hj l)
    · exact absurd hj hnot

theorem stuck_waitCycle [Finite Θ] {P : Θ → List (Op L Θ)} (wf : WF P)
    (bal : Balanced P) (lin : JoinLinear P) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) : WaitCycle s := by
  obtain ⟨i, hi⟩ : ∃ i, s.program i ≠ [] := by
    by_contra h
    exact hstuck.2 fun i => by simpa using (not_exists.mp h) i
  obtain ⟨j, -, hj⟩ := terminal_cycle wf bal lin hreach hstuck.1 hi
  exact ⟨j, hj⟩

/-! ## Permanent mixed cycles -/

theorem WaitsFor.not_fire {s : State L Θ} {i j : Θ} (h : WaitsFor s i j) :
    fire s i = none := by
  rcases h with ⟨l, rest, hi, hl⟩ | ⟨rest, hi, hj⟩
  · simp [fire, hi, hl]
  · simp [fire, hi, hj]

private theorem program_of_ne {s t : State L Θ} {k i : Θ}
    (h : system.step s k t) (hi : i ≠ k) : t.program i = s.program i := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, -, -, rfl⟩ |
    ⟨l, rest, -, -, rfl⟩ | ⟨j, rest, -, -, -, rfl⟩ <;> simp [hi]

/-- An edge whose target is itself waiting cannot be removed by another step. -/
theorem WaitsFor.step {s t : State L Θ} {k x y z : Θ} (hxy : WaitsFor s x y)
    (hyz : WaitsFor s y z) (h : system.step s k t) : WaitsFor t x y := by
  have hkx : x ≠ k := by
    rintro rfl
    change fire s x = some t at h
    rw [hxy.not_fire] at h
    cases h
  have hky : y ≠ k := by
    rintro rfl
    change fire s y = some t at h
    rw [hyz.not_fire] at h
    cases h
  rcases hxy with ⟨l, rest, hx, hl⟩ | ⟨rest, hx, hy⟩
  · refine Or.inl ⟨l, rest, (program_of_ne h hkx).trans hx, ?_⟩
    rcases fire_eq_some_iff.mp h with ⟨m, r, -, hfree, rfl⟩ |
      ⟨m, r, -, hheld, rfl⟩ | ⟨j, r, -, -, -, rfl⟩
    · have hlm : l ≠ m := by rintro rfl; rw [hl] at hfree; cases hfree
      simpa [hlm] using hl
    · have hlm : l ≠ m := by
        rintro rfl
        rw [hl, Option.some.injEq] at hheld
        exact hky hheld
      simpa [hlm] using hl
    · exact hl
  · exact Or.inr ⟨rest, (program_of_ne h hkx).trans hx, by rwa [program_of_ne h hky]⟩

private theorem transGen_step {s t : State L Θ} {k : Θ} (h : system.step s k t) {x y : Θ}
    (hxy : Relation.TransGen (WaitsFor s) x y) (hy : ∃ z, WaitsFor s y z) :
    Relation.TransGen (WaitsFor t) x y := by
  induction hxy with
  | single hxy =>
    obtain ⟨z, hyz⟩ := hy
    exact .single (hxy.step hyz h)
  | tail _ hmy ih =>
    obtain ⟨z, hyz⟩ := hy
    exact .tail (ih ⟨_, hmy⟩) (hmy.step hyz h)

theorem WaitCycle.step {s t : State L Θ} {k : Θ} (hc : WaitCycle s)
    (h : system.step s k t) : WaitCycle t := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨z, hjz, -⟩ := Relation.TransGen.head'_iff.mp hj
  exact ⟨j, transGen_step h hj ⟨z, hjz⟩⟩

theorem WaitCycle.reach {s t : State L Θ} (hc : WaitCycle s) (h : system.Reach s t) :
    WaitCycle t := by
  induction h with
  | refl => exact hc
  | tail _ hm ih => obtain ⟨k, hk⟩ := hm; exact ih.step hk

omit [DecidableEq L] [DecidableEq Θ] in
theorem WaitCycle.not_final {s : State L Θ} (hc : WaitCycle s) : ¬Final s := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨z, hwait, -⟩ := Relation.TransGen.head'_iff.mp hj
  intro hfinal
  rcases hwait with ⟨l, rest, hprog, -⟩ | ⟨rest, hprog, -⟩ <;>
    rw [hfinal j] at hprog <;> cases hprog

theorem WaitCycle.never_final {s : State L Θ} (hc : WaitCycle s) :
    system.interior (fun t => ¬Final t) s := fun _ ht => (hc.reach ht).not_final

/-! ## Termination and exact cycle characterization -/

def rank [Fintype Θ] (s : State L Θ) : ℕ := ∑ i, (s.program i).length

theorem rank_lt [Fintype Θ] {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    rank t < rank s := by
  obtain ⟨op, rest, hk, ht⟩ : ∃ op rest, s.program k = op :: rest ∧
      t.program = Function.update s.program k rest := by
    rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, rfl⟩ |
      ⟨l, rest, hk, -, rfl⟩ | ⟨j, rest, hk, -, -, rfl⟩ <;> exact ⟨_, rest, hk, rfl⟩
  unfold rank
  apply Finset.sum_lt_sum
  · intro i _
    rw [ht]
    by_cases hi : i = k
    · subst i; simp [hk]
    · simp [Function.update_of_ne hi]
  · exact ⟨k, Finset.mem_univ k, by simp [ht, hk]⟩

theorem mustComplete [Fintype Θ] (s : State L Θ) : system.MustComplete s :=
  Subrelation.accessible (fun ⟨_, h⟩ => rank_lt h) ((measure rank).wf.apply s)

theorem WaitCycle.closure_stuck [Fintype Θ] {s : State L Θ} (hc : WaitCycle s) :
    system.closure (Stuck system Final) s := by
  obtain ⟨z, hz, hterm⟩ := (mustComplete s).hasCompletion
  exact ⟨z, hz, hterm, (hc.reach hz).not_final⟩

theorem no_waitCycle_of_deadlockFree [Fintype Θ] {s : State L Θ}
    (h : DeadlockFree system Final s) : system.interior (fun t => ¬WaitCycle t) s := by
  intro t ht hc
  obtain ⟨z, hz, hstuck⟩ := hc.closure_stuck
  exact (deadlockFree_iff_not_closure_stuck.mp h) ⟨z, ht.trans hz, hstuck⟩

/-- Under valid releases, no leaks and one-use joins, all terminal blockage is cyclic. -/
theorem deadlockFree_iff_no_waitCycle [Fintype Θ] {P : Θ → List (Op L Θ)}
    (wf : WF P) (bal : Balanced P) (lin : JoinLinear P) :
    DeadlockFree system Final (root P) ↔ system.interior (fun t => ¬WaitCycle t) (root P) := by
  refine ⟨no_waitCycle_of_deadlockFree, fun h => ?_⟩
  rw [deadlockFree_iff_not_closure_stuck]
  rintro ⟨s, hs, hstuck⟩
  exact h hs (stuck_waitCycle wf bal lin hs hstuck)

end Rule

end Minerva.Process.Deadlock.Join

/-- info: 'Minerva.Process.Deadlock.Join.joinedFinished_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.joinedFinished_root

/-- info: 'Minerva.Process.Deadlock.Join.JoinedFinished.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.JoinedFinished.step

/-- info: 'Minerva.Process.Deadlock.Join.joinedFinished_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.joinedFinished_reach

/-- info: 'Minerva.Process.Deadlock.Join.along_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.along_iff

/-- info: 'Minerva.Process.Deadlock.Join.wf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.wf_iff

/-- info: 'Minerva.Process.Deadlock.Join.ordered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.ordered_iff

/-- info: 'Minerva.Process.Deadlock.Join.fire_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.fire_eq_some_iff

/-- info: 'Minerva.Process.Deadlock.Join.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.terminal_iff

/-- info: 'Minerva.Process.Deadlock.Join.run_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.run_path

/-- info: 'Minerva.Process.Deadlock.Join.held_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.held_append

/-- info: 'Minerva.Process.Deadlock.Join.tracks_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.tracks_root

/-- info: 'Minerva.Process.Deadlock.Join.Tracks.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Tracks.step

/-- info: 'Minerva.Process.Deadlock.Join.tracks_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.tracks_of_reach

/-- info: 'Minerva.Process.Deadlock.Join.Tracks.no_joined_of_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Tracks.no_joined_of_head

/-- info: 'Minerva.Process.Deadlock.Join.Tracks.waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Tracks.waits

/-- info: 'Minerva.Process.Deadlock.Join.terminal_cycle_or_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.terminal_cycle_or_leak

/-- info: 'Minerva.Process.Deadlock.Join.Tracks.not_holder_of_finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Tracks.not_holder_of_finished

/-- info: 'Minerva.Process.Deadlock.Join.terminal_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.terminal_cycle

/-- info: 'Minerva.Process.Deadlock.Join.stuck_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.stuck_waitCycle

/-- info: 'Minerva.Process.Deadlock.Join.WaitsFor.not_fire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitsFor.not_fire

/-- info: 'Minerva.Process.Deadlock.Join.WaitsFor.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitsFor.step

/-- info: 'Minerva.Process.Deadlock.Join.WaitCycle.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitCycle.step

/-- info: 'Minerva.Process.Deadlock.Join.WaitCycle.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitCycle.reach

/-- info: 'Minerva.Process.Deadlock.Join.WaitCycle.not_final' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitCycle.not_final

/-- info: 'Minerva.Process.Deadlock.Join.WaitCycle.never_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitCycle.never_final

/-- info: 'Minerva.Process.Deadlock.Join.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.rank_lt

/-- info: 'Minerva.Process.Deadlock.Join.mustComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.mustComplete

/-- info: 'Minerva.Process.Deadlock.Join.WaitCycle.closure_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.WaitCycle.closure_stuck

/-- info: 'Minerva.Process.Deadlock.Join.no_waitCycle_of_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.no_waitCycle_of_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Join.deadlockFree_iff_no_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.deadlockFree_iff_no_waitCycle
