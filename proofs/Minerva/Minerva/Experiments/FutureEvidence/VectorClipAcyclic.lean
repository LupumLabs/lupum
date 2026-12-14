import Minerva.Experiments.FutureEvidence.VectorRun

/-!
# Clipping is exact at rank zero

 G6 (report lines 541-577) and N3 (intake row G6). `H0 = T + A (n - 1)` is the
`g = 0` instance of `K_0 = n - 1` and matches the plain graph-reachability bound `n - 1`.
The model is the source of
`VectorBoxInvariant` with `d` counters.

`Run S v x w u y` is an enabled run of the edge word `w` from `(v, x)` to `(u, y)`.
`effect w` is the sum of `b - a` over the word, as integers; the marking after a run is
the start plus the effect (`run_effect`). `ZeroCycles S` says that every closed path has
zero effect: this is `g = 0` without linear algebra.

`simple_run`: under `ZeroCycles`, every run has a run with the same endpoints whose controls
are pairwise distinct, so its length is at most `S.n - 1`. The proof deletes a closed
segment: its effect is zero, so the marking after it is the marking before it, and the
rest of the run is unchanged. No guard is relaxed and no new marking is made. Cycle
deletion keeps the original `n` controls (ours).

`minWin_le_H0`: a minimal winner is the backward requirement of a simple run, so every
coordinate is at most `H0 = T + A (n - 1)`. The cap uses no width promise and no `k`. So
the clipped closure at `H0` is exact (`clip_H0_exact`), and at the width-`k` cap
`T + (n k - 1) A` for every `k ≥ 1` (`clip_rankZero_exact`). A rank that decreases along
every edge gives `ZeroCycles` with no closed path except the empty one
(`zeroCycles_of_rank`), hence `clip_acyclic_exact`.

The pins: `chainPin` (two controls, one edge) attains the cap `H0 = 4`; `loopPin` has a
zero-effect loop, so `ZeroCycles` holds with a cycle and no decreasing rank exists.

This file makes no complexity claim. It does not say that every run is simple.
-/

namespace Minerva.Experiments.FutureEvidence.VectorClipAcyclic

open VectorBoxInvariant VectorWidthBound VectorClip VectorRun

variable {d : Nat}

/-- The effect of an edge word: the sum of `b - a`, as integers. -/
def effect {n : Nat} (w : List (Edge n d)) (i : Fin d) : Int :=
  (w.map fun e => (e.b i : Int) - e.a i).sum

variable (S : Source d) in
/-- An enabled run of the edge word `w` from `(v, x)` to `(u, y)`. -/
inductive Run : Fin S.n → Vec d → List (Edge S.n d) → Fin S.n → Vec d → Prop
  | nil (v : Fin S.n) (x : Vec d) : Run v x [] v x
  | cons {v u : Fin S.n} {x y : Vec d} {e : Edge S.n d} {w : List (Edge S.n d)} :
      e ∈ S.edges → e.src = v → e.a ≤ x → Run e.dst (x - e.a + e.b) w u y →
        Run v x (e :: w) u y

variable (S : Source d) in
/-- Every closed path has zero effect. -/
def ZeroCycles : Prop := ∀ v w, Path S v w v → ∀ i, effect w i = 0

variable (S : Source d) in
/-- The rank-zero cap `H0 = T + A (n - 1)`. -/
def H0 : Nat := maxSeed S + maxConsume S * (S.n - 1)

variable {S : Source d}

/-! ## Runs -/

/-- The marking after a run is the start plus the effect. -/
theorem run_effect {v u : Fin S.n} {x y : Vec d} {w : List (Edge S.n d)}
    (r : Run S v x w u y) (i : Fin d) : (y i : Int) = x i + effect w i := by
  induction r with
  | nil => simp [effect]
  | cons _ _ guard _ ih =>
    have g := guard i
    simp only [effect, List.map_cons, List.sum_cons] at ih ⊢
    simp only [Pi.add_apply, Pi.sub_apply] at ih
    rw [Int.natCast_add, Int.natCast_sub g] at ih
    omega

theorem run_concat {v t u : Fin S.n} {x z y : Vec d} {w w' : List (Edge S.n d)}
    (r : Run S v x w t z) (r' : Run S t z w' u y) : Run S v x (w ++ w') u y := by
  induction r with
  | nil => exact r'
  | cons mem src guard _ ih => exact .cons mem src guard (ih r')

theorem run_split {v u : Fin S.n} {x y : Vec d} {w w' : List (Edge S.n d)}
    (r : Run S v x (w ++ w') u y) : ∃ t z, Run S v x w t z ∧ Run S t z w' u y := by
  induction w generalizing v x with
  | nil => exact ⟨v, x, .nil v x, r⟩
  | cons e w ih =>
    cases r with
    | cons mem src guard rest =>
      obtain ⟨t, z, r1, r2⟩ := ih rest
      exact ⟨t, z, .cons mem src guard r1, r2⟩

theorem run_path {v u : Fin S.n} {x y : Vec d} {w : List (Edge S.n d)}
    (r : Run S v x w u y) : Path S v w u := by
  induction r with
  | nil => exact .nil _
  | cons mem src _ _ ih => exact .cons mem src ih

/-- A winning marking has an enabled run to a covering marking. -/
theorem run_of_win {v : Fin S.n} {x : Vec d} (h : Win S v x) :
    ∃ w u y, Run S v x w u y ∧ Covers S u y := by
  obtain ⟨f, path, cover⟩ := h
  have key : ∀ {g : Fin S.n × Vec d}, Relation.ReflTransGen (Step S) g f →
      ∃ w, Run S g.1 g.2 w f.1 f.2 := by
    intro g p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil _ _⟩
    | head step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨w, r⟩ := ih
      exact ⟨e :: w, .cons mem src guard r⟩
  obtain ⟨w, r⟩ := key path
  exact ⟨w, f.1, f.2, r, cover⟩

/-- A run that ends above `s` starts above the backward requirement of its word. -/
theorem theta_le_of_run {v u : Fin S.n} {x y : Vec d} {w : List (Edge S.n d)}
    (r : Run S v x w u y) {s : Vec d} (hs : s ≤ y) : theta w s ≤ x := by
  induction r with
  | nil => exact hs
  | cons _ _ guard _ ih => exact pred_le guard (ih hs)

/-! ## Simple runs -/

private theorem length_le_of_nodup {n : Nat} :
    ∀ m (l : List (Fin n)), l.Nodup → (∀ x ∈ l, x.val < m) → l.length ≤ m
  | 0, [], _, _ => Nat.le_refl _
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero _)
  | m + 1, l, nd, h => by
    by_cases hm : ∃ x ∈ l, x.val = m
    · obtain ⟨x, hx, hv⟩ := hm
      have len := List.length_erase_of_mem hx
      have ih := length_le_of_nodup m (l.erase x) (nd.erase x) fun y hy => by
        obtain ⟨ne, hy'⟩ := (List.Nodup.mem_erase_iff nd).1 hy
        have lt := h y hy'
        have : y.val ≠ m := fun e => ne (Fin.ext (e.trans hv.symm))
        omega
      have pos : 0 < l.length := List.length_pos_of_mem hx
      omega
    · have ih := length_le_of_nodup m l nd fun y hy => by
        have lt := h y hy
        have : y.val ≠ m := fun e => hm ⟨y, hy, e⟩
        omega
      omega

private theorem run_cut {v u t : Fin S.n} {x y : Vec d} {w : List (Edge S.n d)}
    (r : Run S v x w u y) (ht : t ∈ w.map Edge.src ++ [u]) :
    ∃ w₁ w₂ z, w = w₁ ++ w₂ ∧ Run S v x w₁ t z ∧ Run S t z w₂ u y := by
  induction r with
  | nil v x =>
    have : t = v := by simpa using ht
    subst this
    exact ⟨[], [], x, rfl, .nil _ _, .nil _ _⟩
  | @cons v u x y e w mem src guard rest ih =>
    by_cases hv : t = v
    · subst hv
      exact ⟨[], e :: w, x, rfl, .nil _ _, .cons mem src guard rest⟩
    · have ht' : t ∈ w.map Edge.src ++ [u] := by
        simp only [List.map_cons, List.cons_append, List.mem_cons] at ht
        rcases ht with h | h
        · exact absurd (h.trans src) hv
        · exact h
      obtain ⟨w₁, w₂, z, rfl, r₁, r₂⟩ := ih ht'
      exact ⟨e :: w₁, w₂, z, rfl, .cons mem src guard r₁, r₂⟩

/-- Under `ZeroCycles`, every run has a run with the same endpoints whose controls are
pairwise distinct. -/
private theorem simple_run_nodup (hz : ZeroCycles S) {v u : Fin S.n} {x y : Vec d}
    {w : List (Edge S.n d)} (r : Run S v x w u y) :
    ∃ w', Run S v x w' u y ∧ (w'.map Edge.src ++ [u]).Nodup := by
  induction r with
  | nil v x => exact ⟨[], .nil _ _, by simp⟩
  | @cons v u x y e w mem src guard rest ih =>
    obtain ⟨w₁, r₁, nd⟩ := ih
    by_cases hv : v ∈ w₁.map Edge.src ++ [u]
    · obtain ⟨w₂, w₃, z, rfl, r₂, r₃⟩ := run_cut r₁ hv
      have cyc : Run S v x (e :: w₂) v z := .cons mem src guard r₂
      have hz' := hz v _ (run_path cyc)
      have eq : z = x := funext fun i => by
        have := run_effect cyc i
        have := hz' i
        omega
      subst eq
      refine ⟨w₃, r₃, nd.sublist ?_⟩
      simp only [List.map_append, List.append_assoc]
      exact List.sublist_append_right _ _
    · refine ⟨e :: w₁, .cons mem src guard r₁, ?_⟩
      simp only [List.map_cons, List.cons_append, src]
      exact List.nodup_cons.2 ⟨hv, nd⟩

/-- Under `ZeroCycles`, every run has a run with the same endpoints and length at most
`S.n - 1`. -/
theorem simple_run (hz : ZeroCycles S) {v u : Fin S.n} {x y : Vec d}
    {w : List (Edge S.n d)} (r : Run S v x w u y) :
    ∃ w', Run S v x w' u y ∧ w'.length ≤ S.n - 1 := by
  obtain ⟨w', r', nd⟩ := simple_run_nodup hz r
  refine ⟨w', r', ?_⟩
  have := length_le_of_nodup S.n _ nd fun x _ => x.isLt
  simp only [List.length_append, List.length_map, List.length_singleton] at this
  omega

/-! ## The rank-zero cap -/

/-- Under `ZeroCycles`, every minimal winner is at most `H0 = T + A (n - 1)` in every
coordinate. -/
theorem minWin_le_H0 (hz : ZeroCycles S) {v : Fin S.n} {p : Vec d} (hp : MinWin S v p)
    (i : Fin d) : p i ≤ H0 S := by
  obtain ⟨w, u, y, r, s, mem, le⟩ := run_of_win hp.1
  obtain ⟨w', r', len⟩ := simple_run hz r
  have path := run_path r'
  have eq := hp.2 _ (win_of_path path mem) (theta_le_of_run r' le)
  rw [← eq]
  have b := theta_le path (T := maxSeed S) (fun j => seed_le mem j) i
  have m := Nat.mul_le_mul_left (maxConsume S) len
  simp only [H0]
  omega

/-- Under `ZeroCycles` the clipped closure at `H0` is exact. -/
theorem clip_H0_exact (hz : ZeroCycles S) (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ ∃ r ∈ Clip S (H0 S) v, r ≤ x :=
  win_iff_clip (fun _ _ hp i => minWin_le_H0 hz hp i) v x

/-- Under `ZeroCycles` the clipped closure at the width-`k` cap `T + (n k - 1) A` is exact
for every `k ≥ 1`. -/
theorem clip_rankZero_exact (hz : ZeroCycles S) {k : Nat} (hk : 1 ≤ k) (v : Fin S.n)
    (x : Vec d) :
    Win S v x ↔ ∃ r ∈ Clip S (maxSeed S + (S.n * k - 1) * maxConsume S) v, r ≤ x := by
  refine win_iff_clip (fun _ _ hp i => ?_) v x
  have h := minWin_le_H0 hz hp i
  have nk : S.n ≤ S.n * k := Nat.le_mul_of_pos_right _ hk
  have m := Nat.mul_le_mul_left (maxConsume S) (show S.n - 1 ≤ S.n * k - 1 by omega)
  rw [Nat.mul_comm (S.n * k - 1)]
  simp only [H0] at h
  omega

/-- A rank that decreases along every edge leaves only the empty closed path. -/
theorem zeroCycles_of_rank (ρ : Fin S.n → Nat) (hρ : ∀ e ∈ S.edges, ρ e.dst < ρ e.src) :
    ZeroCycles S := by
  have key : ∀ {v u w}, Path S v w u → ρ u + w.length ≤ ρ v := by
    intro v u w p
    induction p with
    | nil => simp
    | cons mem src _ ih =>
      have := hρ _ mem
      rw [src] at this
      simp only [List.length_cons]
      omega
  intro v w p i
  have := key p
  have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst e
  rfl

/-- N3: on an acyclic control graph, given by a rank that decreases along every edge, the
clipped closure at the width-`k` cap is exact for every `k ≥ 1`. -/
theorem clip_acyclic_exact (ρ : Fin S.n → Nat) (hρ : ∀ e ∈ S.edges, ρ e.dst < ρ e.src)
    {k : Nat} (hk : 1 ≤ k) (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ ∃ r ∈ Clip S (maxSeed S + (S.n * k - 1) * maxConsume S) v, r ≤ x :=
  clip_rankZero_exact (zeroCycles_of_rank ρ hρ) hk v x

/-! ## Pins -/

/-- Two controls and one edge `0 → 1` that consumes `3`; the seed `1` is at control `1`. -/
abbrev chainPin : Source 1 :=
  ⟨2, [⟨0, 1, fun _ => 3, fun _ => 0⟩], fun v => if v.val = 1 then [fun _ => 1] else []⟩

private theorem chainPin_win_le {y : Vec 1} (h : Win chainPin 0 y) : 4 ≤ y 0 := by
  rcases (win_iff _ _).1 h with ⟨s, mem, _⟩ | ⟨e, mem, _, guard, w⟩
  · simp at mem
  · rcases List.mem_singleton.1 mem with rfl
    have g := guard 0
    rcases (win_iff _ _).1 w with ⟨s, mem', le⟩ | ⟨e', mem', src', _, _⟩
    · have hs : s = fun _ => 1 := by simpa using mem'
      subst hs
      have := le 0
      simp only [Pi.add_apply, Pi.sub_apply] at this g
      omega
    · rcases List.mem_singleton.1 mem' with rfl
      exact absurd src' (by decide)

/-- The cap is attained: `H0 = 4` and the constant marking `4` is a minimal winner at
control `0`. -/
theorem chainPin_attains : H0 chainPin = 4 ∧ MinWin chainPin 0 (fun _ => H0 chainPin) := by
  have h4 : H0 chainPin = 4 := by decide
  refine ⟨h4, ?_, fun y wy le => funext fun i => ?_⟩
  · rw [h4]
    exact (win_iff _ _).2 (Or.inr ⟨_, List.mem_singleton_self _, rfl,
      fun _ => Nat.le_of_ble_eq_true rfl,
      win_of_covers ⟨fun _ => 1, by simp, fun _ => Nat.le_of_ble_eq_true rfl⟩⟩)
  · have e : i = 0 := Fin.fin_one_eq_zero i
    subst e
    have a := chainPin_win_le wy
    have b : y 0 ≤ H0 chainPin := le 0
    show y 0 = H0 chainPin
    rw [h4] at b ⊢
    omega

/-- One control with a loop that consumes `1` and produces `1`; the seed is `2`. -/
abbrev loopPin : Source 1 :=
  ⟨1, [⟨0, 0, fun _ => 1, fun _ => 1⟩], fun _ => [fun _ => 2]⟩

/-- `ZeroCycles` holds with a cycle present, and no rank decreases along the loop. -/
theorem loopPin_zeroCycles :
    ZeroCycles loopPin ∧ Path loopPin 0 [⟨0, 0, fun _ => 1, fun _ => 1⟩] 0 ∧
      ¬ ∃ ρ : Fin loopPin.n → Nat, ∀ e ∈ loopPin.edges, ρ e.dst < ρ e.src := by
  refine ⟨fun v w p i => ?_, .cons (List.mem_singleton_self _) rfl (.nil _), ?_⟩
  · have edges := path_edges p
    clear p
    induction w with
    | nil => rfl
    | cons e w ih =>
      have he := List.mem_singleton.1 (edges e List.mem_cons_self)
      subst he
      have := ih fun e' m => edges e' (List.mem_cons_of_mem _ m)
      simp only [effect, List.map_cons, List.sum_cons] at this ⊢
      omega
  · rintro ⟨ρ, hρ⟩
    exact Nat.lt_irrefl _ (hρ _ (List.mem_singleton_self _))

end Minerva.Experiments.FutureEvidence.VectorClipAcyclic

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.effect' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.effect

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.Run

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.ZeroCycles' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.ZeroCycles

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.H0' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.H0

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_effect

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_concat' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_concat

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_split' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_split

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_path

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_of_win' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.run_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.theta_le_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.theta_le_of_run

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.simple_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.simple_run

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.minWin_le_H0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.minWin_le_H0

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_H0_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_H0_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_rankZero_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_rankZero_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.zeroCycles_of_rank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.zeroCycles_of_rank

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_acyclic_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.clip_acyclic_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.chainPin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.chainPin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.chainPin_attains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.chainPin_attains

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.loopPin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.loopPin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClipAcyclic.loopPin_zeroCycles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClipAcyclic.loopPin_zeroCycles
