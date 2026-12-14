import Minerva.Experiments.FutureEvidence.VectorWidthBound

/-!
# The clipped closure under a coordinate cap

 D1 (report lines 377-415; audit G2): the semantic content of the clipped search.
No complexity claim is made.

`clip c x` is the coordinatewise minimum of `x` and `c`. If every minimal winning
marking at every control is at most `c` in each coordinate, clipping keeps every winning
set (`win_clip_iff`): a minimal winner below `x` is also below `clip c x`.

`Clip S c` is the least family that holds the seeds and, for each edge `e` and member `t`
at `e.dst`, the clipped predecessor `clip c (pred e t)` at `e.src`. Every winning marking
lies above a member, with no hypothesis (`clip_sound`): the upward closure of `Clip S c`
holds the seeds and is closed under `pred`, because `clip c (pred e t) ≤ pred e t`. Under
the cap every member wins (`clipped_exact`), by `win_pred` and `win_clip_iff`. So the
upward closure of `Clip S c` is the winning set (`win_iff_clip`).

Under the all-control promise of at most `k` points, `le_gap_widthK` of
`VectorWidthBound` gives the cap `maxSeed S + (n k - 1) maxConsume S`, and with it
`Clip` is exact (`win_iff_clip_widthK`).

The cap hypothesis is necessary. On `twoLoop` (report line 419) the exact basis is
`{(1,1), (3,0)}`. With `c = 1`, `(1,0)` is a member and `(1,0)` loses (`clip_pin`).
-/

namespace Minerva.Experiments.FutureEvidence.VectorClip

open VectorBoxInvariant VectorWidthBound

variable {d : Nat} {S : Source d}

/-- The coordinatewise minimum of `x` and `c`. -/
def clip (c : Nat) (x : Vec d) : Vec d := fun i => min (x i) c

theorem clip_le (c : Nat) (x : Vec d) : clip c x ≤ x := fun _ => Nat.min_le_left _ _

variable (S) in
/-- A winning marking with no smaller winning marking. -/
def MinWin (v : Fin S.n) (x : Vec d) : Prop :=
  Win S v x ∧ ∀ y, Win S v y → y ≤ x → y = x

/-! ## Minimal winners -/

private def size (x : Vec d) : Nat := ((List.finRange d).map x).sum

private theorem sum_le_sum {l : List (Fin d)} {x y : Vec d} (le : y ≤ x) :
    (l.map y).sum ≤ (l.map x).sum := by
  induction l with
  | nil => simp
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h : y k ≤ x k := le k
    omega

private theorem sum_lt_sum {l : List (Fin d)} {x y : Vec d} (le : y ≤ x) {k : Fin d}
    (hk : k ∈ l) (lt : y k < x k) : (l.map y).sum < (l.map x).sum := by
  induction l with
  | nil => cases hk
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hj : y j ≤ x j := le j
    rcases List.mem_cons.1 hk with rfl | hk'
    · have := sum_le_sum (l := l) le
      omega
    · have := ih hk'
      omega

private theorem size_lt {x y : Vec d} (le : y ≤ x) (ne : y ≠ x) : size y < size x := by
  obtain ⟨k, hk⟩ : ∃ k, y k ≠ x k := by
    by_contra hn
    exact ne (funext fun k => by
      by_contra h
      exact hn ⟨k, h⟩)
  have h : y k ≤ x k := le k
  exact sum_lt_sum le (List.mem_finRange k) (by omega)

/-- Every winning marking lies above a minimal winning marking. -/
theorem exists_minWin_le {v : Fin S.n} {x : Vec d} (h : Win S v x) :
    ∃ p, MinWin S v p ∧ p ≤ x := by
  have key : ∀ m, ∀ x : Vec d, size x = m → Win S v x → ∃ p, MinWin S v p ∧ p ≤ x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hs h
      by_cases hm : ∀ y, Win S v y → y ≤ x → y = x
      · exact ⟨x, ⟨h, hm⟩, le_rfl⟩
      · obtain ⟨y, wy, le, ne⟩ : ∃ y, Win S v y ∧ y ≤ x ∧ y ≠ x := by
          by_contra hn
          exact hm fun y wy le => by
            by_contra ne
            exact hn ⟨y, wy, le, ne⟩
        obtain ⟨p, hp, le'⟩ := ih (size y) (hs ▸ size_lt le ne) y rfl wy
        exact ⟨p, hp, le_trans le' le⟩
  exact key _ x rfl h

/-! ## Clipping keeps the winning sets -/

/-- If every minimal winning marking is at most `c` in each coordinate, clipping at `c`
keeps every winning set. -/
theorem win_clip_iff {c : Nat} (cap : ∀ v p, MinWin S v p → ∀ i, p i ≤ c) (v : Fin S.n)
    (x : Vec d) : Win S v x ↔ Win S v (clip c x) := by
  refine ⟨fun h => ?_, fun h => win_mono h (clip_le c x)⟩
  obtain ⟨p, hp, le⟩ := exists_minWin_le h
  exact win_mono hp.1 fun i => Nat.le_min.2 ⟨le i, cap v p hp i⟩

/-! ## The clipped closure -/

variable (S) in
/-- The seeds, and the clipped predecessor of each member across each edge. -/
inductive Clip (c : Nat) : Fin S.n → Set (Vec d)
  | seed {v : Fin S.n} {s : Vec d} : s ∈ S.seeds v → Clip c v s
  | step {e : Edge S.n d} {t : Vec d} : e ∈ S.edges → Clip c e.dst t →
      Clip c e.src (clip c (VectorBoxInvariant.pred e t))

/-- Every winning marking lies above a member of the clipped closure. No cap is used. -/
theorem clip_sound {c : Nat} {v : Fin S.n} {x : Vec d} (h : Win S v x) :
    ∃ r ∈ Clip S c v, r ≤ x := by
  obtain ⟨f, path, cover⟩ := h
  have key : ∀ {g : Fin S.n × Vec d}, Relation.ReflTransGen (Step S) g f →
      ∃ r ∈ Clip S c g.1, r ≤ g.2 := by
    intro g p
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨s, mem, le⟩ := cover
      exact ⟨s, .seed mem, le⟩
    | head step _ ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      obtain ⟨t, ht, le⟩ := ih
      rw [← src]
      exact ⟨_, Clip.step mem ht, le_trans (clip_le c _) (pred_le guard le)⟩
  exact key path

/-- Under the cap every marking above a member of the clipped closure wins. -/
theorem clipped_exact {c : Nat} (cap : ∀ v p, MinWin S v p → ∀ i, p i ≤ c) {v : Fin S.n}
    {x : Vec d} (h : ∃ r ∈ Clip S c v, r ≤ x) : Win S v x := by
  obtain ⟨r, hr, le⟩ := h
  refine win_mono ?_ le
  clear le
  induction hr with
  | seed mem => exact win_of_covers ⟨_, mem, le_rfl⟩
  | step mem _ ih => exact (win_clip_iff cap _ _).1 (win_pred mem ih)

/-- Under the cap the upward closure of the clipped closure is the winning set. -/
theorem win_iff_clip {c : Nat} (cap : ∀ v p, MinWin S v p → ∀ i, p i ≤ c) (v : Fin S.n)
    (x : Vec d) : Win S v x ↔ ∃ r ∈ Clip S c v, r ≤ x :=
  ⟨clip_sound, clipped_exact cap⟩

/-- Under the all-control promise of at most `k` points, the cap
`maxSeed S + (n k - 1) maxConsume S` of `le_gap_widthK` makes the clipped closure
exact. -/
theorem win_iff_clip_widthK {C : Fin S.n → List (Vec d)} (hx : ∀ v, WinSet S v = Up S C v)
    (hc : Antichain S C) {k : Nat} (hk : ∀ v, (C v).length ≤ k) (v : Fin S.n) (x : Vec d) :
    Win S v x ↔ ∃ r ∈ Clip S (maxSeed S + (S.n * k - 1) * maxConsume S) v, r ≤ x := by
  refine win_iff_clip (fun u p hp i => ?_) v x
  have mem : p ∈ Up S C u := by
    have : p ∈ WinSet S u := hp.1
    rwa [hx u] at this
  obtain ⟨q, hq, le⟩ := mem
  have wq : Win S u q := by
    have : q ∈ Up S C u := ⟨q, hq, le_rfl⟩
    rw [← hx u] at this
    exact this
  have eq := hp.2 q wq le
  subst eq
  exact le_gap_widthK hx hc hk hq i

/-! ## The cap is necessary -/

/-- On `twoLoop` with `c = 1` the clipped closure holds `(1,0)`, and `(1,0)` loses. So
the cap hypothesis of `clipped_exact` is necessary, and the cap fails at `c = 1`. -/
theorem clip_pin :
    vec2 1 0 ∈ Clip twoLoop 1 0 ∧ ¬ Win twoLoop 0 (vec2 1 0) ∧
      ¬ ∀ v p, MinWin twoLoop v p → ∀ i, p i ≤ 1 := by
  have mem : vec2 1 0 ∈ Clip twoLoop 1 0 := by
    have h := Clip.step (S := twoLoop) (c := 1) (e := ⟨0, 0, vec2 2 0, vec2 0 1⟩)
      (List.mem_singleton_self _) (Clip.seed (v := 0) (List.mem_singleton_self (vec2 1 1)))
    have eq : clip 1 (VectorBoxInvariant.pred (⟨0, 0, vec2 2 0, vec2 0 1⟩ : Edge 1 2)
        (vec2 1 1)) = vec2 1 0 := by
      funext k
      obtain ⟨_ | _ | k, hk⟩ := k
      · rfl
      · rfl
      · omega
    rw [eq] at h
    exact h
  have lose : ¬ Win twoLoop 0 (vec2 1 0) := by
    intro w
    have : vec2 1 0 ∈ WinSet twoLoop 0 := w
    rw [twoLoop_exact] at this
    obtain ⟨c, hc, le⟩ := this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd (le 1) (by decide)
    · exact absurd (le 0) (by decide)
  exact ⟨mem, lose, fun cap => lose (clipped_exact cap ⟨_, mem, le_rfl⟩)⟩

end Minerva.Experiments.FutureEvidence.VectorClip

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.clip' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.clip

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.clip_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.clip_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.MinWin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.MinWin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.exists_minWin_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.exists_minWin_le

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.win_clip_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.win_clip_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.Clip' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.Clip

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.clip_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.clip_sound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.clipped_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.clipped_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.win_iff_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.win_iff_clip

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.win_iff_clip_widthK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.win_iff_clip_widthK

/-- info: 'Minerva.Experiments.FutureEvidence.VectorClip.clip_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorClip.clip_pin
