import Minerva.Experiments.FutureEvidence.VectorClip

/-!
# Edge words and backward requirements

 (report lines 287-291) `C_run(p)` and G6; audit G11. The model is the
source of `VectorBoxInvariant` with `d` counters. This file is the shared run layer of
the coverability lane.

`Path S v w u` says that the edge word `w` chains from control `v` to control `u` through
edges of the source. Guards are not part of a path. `theta w s` is the backward
requirement of `w` at the seed `s`: the iterate of the exact predecessor `pred` along the
word, last edge first. Each edge adds at most `A = maxConsume S` to each coordinate, so a
seed bounded by `T` gives a requirement bounded by `T + A |w|` (`theta_le`). Production
does not enter the bound.

A requirement wins at the start of its path (`win_of_path`). Conversely every winning
marking lies above the requirement of some path to a seed (`exists_path_of_win`). No
length bound is stated here; the run-bound hypothesis of `VectorBackwardGrid` adds it.
-/

namespace Minerva.Experiments.FutureEvidence.VectorRun

open VectorBoxInvariant VectorWidthBound

variable {d : Nat}

variable (S : Source d) in
/-- Edge words that chain from `v` to `u` through edges of the source. -/
inductive Path : Fin S.n → List (Edge S.n d) → Fin S.n → Prop
  | nil (v : Fin S.n) : Path v [] v
  | cons {v u : Fin S.n} {e : Edge S.n d} {w : List (Edge S.n d)} :
      e ∈ S.edges → e.src = v → Path e.dst w u → Path v (e :: w) u

/-- The backward requirement of `w` at `s`: `pred` along the word, last edge first. -/
def theta {n : Nat} (w : List (Edge n d)) (s : Vec d) : Vec d :=
  w.foldr VectorBoxInvariant.pred s

theorem theta_nil {n : Nat} (s : Vec d) : theta ([] : List (Edge n d)) s = s := rfl

theorem theta_cons {n : Nat} (e : Edge n d) (w : List (Edge n d)) (s : Vec d) :
    theta (e :: w) s = VectorBoxInvariant.pred e (theta w s) := rfl

theorem theta_append {n : Nat} (w w' : List (Edge n d)) (s : Vec d) :
    theta (w ++ w') s = theta w (theta w' s) := List.foldr_append

/-- Each edge adds at most `A` to each coordinate of a requirement. -/
theorem theta_le_of {n : Nat} {A T : Nat} {w : List (Edge n d)} (hA : ∀ e ∈ w, ∀ i, e.a i ≤ A)
    {s : Vec d} (hs : ∀ i, s i ≤ T) (i : Fin d) : theta w s i ≤ T + A * w.length := by
  induction w with
  | nil =>
    have := hs i
    change s i ≤ T + A * 0
    omega
  | cons e w ih =>
    have h1 := ih fun e' m => hA e' (List.mem_cons_of_mem _ m)
    have h2 := hA e List.mem_cons_self i
    rw [theta_cons, List.length_cons, Nat.mul_succ]
    change e.a i + (theta w s i - e.b i) ≤ _
    omega

variable {S : Source d}

theorem path_edges {v u : Fin S.n} {w : List (Edge S.n d)} (p : Path S v w u) :
    ∀ e ∈ w, e ∈ S.edges := by
  induction p with
  | nil => exact fun _ h => nomatch h
  | cons mem _ _ ih =>
    intro e' m
    rcases List.mem_cons.1 m with rfl | m
    · exact mem
    · exact ih e' m

/-- Along a path, a seed bounded by `T` gives a requirement bounded by
`T + maxConsume S * w.length`. -/
theorem theta_le {v u : Fin S.n} {w : List (Edge S.n d)} (p : Path S v w u) {s : Vec d}
    {T : Nat} (hs : ∀ i, s i ≤ T) (i : Fin d) :
    theta w s i ≤ T + maxConsume S * w.length :=
  theta_le_of (fun e m j => consume_le (path_edges p e m) j) hs i

theorem path_append {v u t : Fin S.n} {w w' : List (Edge S.n d)} (p : Path S v w u)
    (q : Path S u w' t) : Path S v (w ++ w') t := by
  induction p with
  | nil => exact q
  | cons mem src _ ih => exact .cons mem src (ih q)

/-- A path along a concatenation splits at a control. -/
theorem path_split {v t : Fin S.n} {w w' : List (Edge S.n d)} (p : Path S v (w ++ w') t) :
    ∃ u, Path S v w u ∧ Path S u w' t := by
  induction w generalizing v with
  | nil => exact ⟨v, .nil v, p⟩
  | cons e w ih =>
    cases p with
    | cons mem src rest =>
      obtain ⟨u, p1, p2⟩ := ih rest
      exact ⟨u, .cons mem src p1, p2⟩

/-- The requirement of a path to a seed wins at the start of the path. -/
theorem win_of_path {v u : Fin S.n} {w : List (Edge S.n d)} (p : Path S v w u) {s : Vec d}
    (hs : s ∈ S.seeds u) : Win S v (theta w s) := by
  induction p with
  | nil => exact win_of_covers ⟨s, hs, le_rfl⟩
  | cons mem src _ ih =>
    subst src
    exact win_pred mem (ih hs)

/-- Every winning marking lies above the requirement of a path to a seed. -/
theorem exists_path_of_win {v : Fin S.n} {x : Vec d} (h : Win S v x) :
    ∃ u w s, Path S v w u ∧ s ∈ S.seeds u ∧ theta w s ≤ x := by
  obtain ⟨f, path, cover⟩ := h
  have key : ∀ {g : Fin S.n × Vec d}, Relation.ReflTransGen (Step S) g f →
      ∃ u w s, Path S g.1 w u ∧ s ∈ S.seeds u ∧ theta w s ≤ g.2 := by
    intro g p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s, mem, le⟩ := cover
      exact ⟨f.1, [], s, .nil _, mem, le⟩
    | head step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨u, w, s, p, hs, le⟩ := ih
      exact ⟨u, e :: w, s, .cons mem src p, hs, pred_le guard le⟩
  exact key path

end Minerva.Experiments.FutureEvidence.VectorRun

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.Path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.Path

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta_nil

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta_cons

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta_append

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta_le_of

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.path_edges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.path_edges

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.theta_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.theta_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.path_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.path_append

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.path_split' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.path_split

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.win_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.win_of_path

/-- info: 'Minerva.Experiments.FutureEvidence.VectorRun.exists_path_of_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorRun.exists_path_of_win
