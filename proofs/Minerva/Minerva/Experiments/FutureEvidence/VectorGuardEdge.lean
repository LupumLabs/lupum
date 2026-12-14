import Minerva.Experiments.FutureEvidence.VectorWidthBound

/-!
# Dominated edges keep an exact family

 G7 (intake row G7; report line 301), the semantic core of N8. The report states:
"Adding an edge whose entire enabled set is already winning at its source cannot create a
new winner there or anywhere upstream, provided the old winning family is retained." The
invariant is the predecessor calculation.

`extend S extra` adds the edges `extra` to `S`, with the same controls and seeds. An edge
`e` is dominated by a family `C` when the predecessor of each listed point at `e.dst` is
above a listed point at `e.src`. `exact_extend`: if `C` is exact for `S` and each added
edge is dominated, `C` is exact for `extend S extra`; so no winning set changes
(`winSet_extend`). The proof is `win_mem_up` on the extended source: exactness of `C`
gives `UpperIncl` for the old edges (`upperIncl_of_exact`), domination gives it for the
new edges, and old runs stay runs.

`highGuard v w H` consumes `H` in every coordinate and produces zero. It is dominated
when `C v` has a point at most `H` in each coordinate (`dominated_highGuard`). Under the
exact cap `C₀ = T + (n k - 1) A` of `le_gap_widthK` and `H = max C₀ 1 + 1`, any list of
high guards between controls with nonempty lists keeps the exact family
(`exact_highGuard_widthK`; step 4 of N8). The pin `twoLoop_highGuard` adds a high guard
loop to `twoLoop`.

The second part is guard splitting. `split S e rest`
replaces the edge `e : v → w` by a consume-only edge to a new private control and a
produce-only edge from it to `w`; `rest` holds the other edges. The private list is
`(C w).map (· - e.b)`, the report's `(t - b_e)⁺` before minimization. `split_exact`: if `C`
is exact for `S`, the extended family is exact for the split source; so the winning set
at each original control is unchanged (`winSet_split`).

This file makes no complexity claim and does not prove N8 in full.
-/

namespace Minerva.Experiments.FutureEvidence.VectorGuardEdge

open VectorBoxInvariant VectorWidthBound

variable {d : Nat}

variable (S : Source d) in
/-- `C` is exact for `S`: at every control the winning set is the upward closure. -/
def Exact (C : Fin S.n → List (Vec d)) : Prop := ∀ v, WinSet S v = Up S C v

/-- The predecessor of each listed point at `e.dst` is above a listed point at `e.src`. -/
def Dominated {n : Nat} (C : Fin n → List (Vec d)) (e : Edge n d) : Prop :=
  ∀ t ∈ C e.dst, ∃ c ∈ C e.src, c ≤ pred e t

/-- `S` with the edges `extra` added. -/
def extend (S : Source d) (extra : List (Edge S.n d)) : Source d :=
  ⟨S.n, S.edges ++ extra, S.seeds⟩

variable {S : Source d}

private theorem win_of_up {C : Fin S.n → List (Vec d)} (hx : Exact S C) {v : Fin S.n}
    {x : Vec d} (h : x ∈ Up S C v) : Win S v x := by
  have : x ∈ WinSet S v := (hx v).symm ▸ h
  exact this

private theorem up_of_win {C : Fin S.n → List (Vec d)} (hx : Exact S C) {v : Fin S.n}
    {x : Vec d} (h : Win S v x) : x ∈ Up S C v := by
  have : x ∈ WinSet S v := h
  exact hx v ▸ this

/-- An exact family is upper-inclusive. -/
theorem upperIncl_of_exact {C : Fin S.n → List (Vec d)} (hx : Exact S C) : UpperIncl S C :=
  ⟨fun _ s mem => up_of_win hx (win_of_covers ⟨s, mem, fun _ => Nat.le_refl _⟩),
    fun _ mem t ht => up_of_win hx (win_pred mem (win_of_up hx ⟨t, ht, fun _ => Nat.le_refl _⟩))⟩

/-- Old runs stay runs. -/
theorem win_extend {extra : List (Edge S.n d)} {v : Fin S.n} {x : Vec d} (h : Win S v x) :
    Win (extend S extra) v x := by
  obtain ⟨c, path, cover⟩ := h
  refine ⟨c, ?_, cover⟩
  clear cover
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e, mem, src, guard, rfl⟩ := step
    exact ih.tail ⟨e, List.mem_append_left _ mem, src, guard, rfl⟩

/-- The R:301 principle: dominated edges keep an exact family exact. -/
theorem exact_extend {C : Fin S.n → List (Vec d)} (hx : Exact S C)
    {extra : List (Edge S.n d)} (dom : ∀ e ∈ extra, Dominated C e) :
    Exact (extend S extra) C := by
  have incl : UpperIncl (extend S extra) C := by
    refine ⟨(upperIncl_of_exact hx).1, fun e mem t ht => ?_⟩
    rcases List.mem_append.1 mem with old | new
    · exact (upperIncl_of_exact hx).2 e old t ht
    · exact dom e new t ht
  intro v
  refine Set.ext fun x => ⟨win_mem_up incl, fun h => win_extend (win_of_up hx h)⟩

/-- No winning set changes. -/
theorem winSet_extend {C : Fin S.n → List (Vec d)} (hx : Exact S C)
    {extra : List (Edge S.n d)} (dom : ∀ e ∈ extra, Dominated C e) (v : Fin S.n) :
    WinSet (extend S extra) v = WinSet S v :=
  (exact_extend hx dom v).trans (hx v).symm

/-! ## High guards -/

/-- The edge `v → w` that consumes `H` in every coordinate and produces zero. -/
def highGuard {n : Nat} (v w : Fin n) (H : Nat) : Edge n d := ⟨v, w, fun _ => H, 0⟩

/-- A high guard is dominated when its source lists a point at most `H`. -/
theorem dominated_highGuard {n : Nat} {C : Fin n → List (Vec d)} {v w : Fin n} {H : Nat}
    (hc : ∃ c ∈ C v, ∀ i, c i ≤ H) : Dominated C (highGuard v w H) := by
  intro t _
  obtain ⟨c, mem, le⟩ := hc
  refine ⟨c, mem, fun i => ?_⟩
  have := le i
  change c i ≤ H + (t i - 0)
  omega

/-- Step 4 of N8. Under the exact antichain family of width `k`, high guards with
`H = max C₀ 1 + 1` between controls with nonempty lists keep the family exact. -/
theorem exact_highGuard_widthK {C : Fin S.n → List (Vec d)} (hx : Exact S C)
    (hc : Antichain S C) {k : Nat} (hk : ∀ v, (C v).length ≤ k)
    (pairs : List (Fin S.n × Fin S.n)) (ne : ∀ p ∈ pairs, C p.1 ≠ []) :
    Exact (extend S (pairs.map fun p =>
      highGuard p.1 p.2 (max (maxSeed S + (S.n * k - 1) * maxConsume S) 1 + 1))) C := by
  refine exact_extend hx fun e mem => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 mem
  obtain ⟨c, hc'⟩ := List.exists_mem_of_ne_nil _ (ne p hp)
  refine dominated_highGuard ⟨c, hc', fun i => ?_⟩
  have := le_gap_widthK hx hc hk hc' i
  omega

/-- The pin: a high guard loop with `H = 4` on `twoLoop` keeps the basis
`{(1,1), (3,0)}`. -/
theorem twoLoop_highGuard (v : Fin twoLoop.n) :
    WinSet (extend twoLoop [highGuard 0 0 4]) v = Up twoLoop twoLoopBasis v := by
  refine exact_extend (extra := [highGuard 0 0 4]) twoLoop_exact (fun e mem => ?_) v
  rcases List.mem_singleton.1 mem with rfl
  exact dominated_highGuard ⟨vec2 3 0, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    fun i => by
      unfold vec2
      split <;> omega⟩

/-! ## Guard splitting -/

/-- An edge of `S` on the first `S.n` controls of `S.n + 1`. -/
def lift {n : Nat} (e : Edge n d) : Edge (n + 1) d := ⟨e.src.castSucc, e.dst.castSucc, e.a, e.b⟩

/-- Replace `e : v → w` by `v → p` consuming `e.a` and `p → w` producing `e.b`, with the
private control `p = Fin.last S.n`; `rest` holds the other edges. -/
def split (S : Source d) (e : Edge S.n d) (rest : List (Edge S.n d)) : Source d :=
  ⟨S.n + 1, rest.map lift ++
      [⟨e.src.castSucc, Fin.last S.n, e.a, 0⟩, ⟨Fin.last S.n, e.dst.castSucc, 0, e.b⟩],
    Fin.lastCases [] S.seeds⟩

/-- The family of the split source: `C` at the original controls and `(C w).map (· - e.b)`
at the private control. -/
def splitFamily (C : Fin S.n → List (Vec d)) (e : Edge S.n d) : Fin (S.n + 1) → List (Vec d) :=
  Fin.lastCases ((C e.dst).map fun t => t - e.b) C

/-- Guard splitting keeps an exact family exact, with the private list
`(C w).map (· - e.b)`. `rest` must hold every other edge and nothing new. -/
theorem split_exact {C : Fin S.n → List (Vec d)} (hx : Exact S C) {e : Edge S.n d}
    (he : e ∈ S.edges) {rest : List (Edge S.n d)} (hr : ∀ f ∈ rest, f ∈ S.edges)
    (hall : ∀ f ∈ S.edges, f = e ∨ f ∈ rest) :
    Exact (split S e rest) (splitFamily C e) := by
  have inclS := upperIncl_of_exact hx
  have incl : UpperIncl (split S e rest) (splitFamily C e) := by
    refine ⟨fun u s mem => ?_, fun f mem t ht => ?_⟩
    · cases u using Fin.lastCases with
      | last => simp [split] at mem
      | cast v =>
        simp only [split, Fin.lastCases_castSucc] at mem
        simpa [splitFamily] using inclS.1 v s mem
    · rcases List.mem_append.1 mem with old | new
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 old
        change t ∈ splitFamily C e f.dst.castSucc at ht
        change ∃ c ∈ splitFamily C e f.src.castSucc, c ≤ pred f t
        simp only [splitFamily, Fin.lastCases_castSucc] at ht ⊢
        exact inclS.2 f (hr f hf) t ht
      · rcases List.mem_cons.1 new with rfl | new
        · change t ∈ splitFamily C e (Fin.last S.n) at ht
          change ∃ c ∈ splitFamily C e e.src.castSucc,
            c ≤ pred (⟨e.src.castSucc, Fin.last S.n, e.a, 0⟩ : Edge (S.n + 1) d) t
          simp only [splitFamily, Fin.lastCases_last, Fin.lastCases_castSucc] at ht ⊢
          obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
          obtain ⟨c, hc, le⟩ := inclS.2 e he t' ht'
          refine ⟨c, hc, fun i => ?_⟩
          have := le i
          simp only [pred, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
          omega
        · rcases List.mem_singleton.1 new with rfl
          change t ∈ splitFamily C e e.dst.castSucc at ht
          change ∃ c ∈ splitFamily C e (Fin.last S.n),
            c ≤ pred (⟨Fin.last S.n, e.dst.castSucc, 0, e.b⟩ : Edge (S.n + 1) d) t
          simp only [splitFamily, Fin.lastCases_last, Fin.lastCases_castSucc] at ht ⊢
          refine ⟨t - e.b, List.mem_map_of_mem ht, fun i => ?_⟩
          simp only [pred, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
          omega
  have sim : ∀ {v : Fin S.n} {x : Vec d}, Win S v x → Win (split S e rest) v.castSucc x := by
    intro v x h
    obtain ⟨c, path, cover⟩ := h
    have run : ∀ {g : Fin S.n × Vec d}, Relation.ReflTransGen (Step S) (v, x) g →
        Relation.ReflTransGen (Step (split S e rest)) (v.castSucc, x) (g.1.castSucc, g.2) := by
      intro g p
      induction p with
      | refl => exact .refl
      | tail _ step ih =>
        obtain ⟨f, mem, src, guard, rfl⟩ := step
        rcases hall f mem with rfl | hf
        · refine (ih.tail ⟨⟨_, Fin.last S.n, f.a, 0⟩, List.mem_append_right _
            List.mem_cons_self, by simp [← src], guard, rfl⟩).tail
            ⟨⟨Fin.last S.n, f.dst.castSucc, 0, f.b⟩, List.mem_append_right _
              (List.mem_cons_of_mem _ List.mem_cons_self), rfl, fun _ => Nat.zero_le _, ?_⟩
          refine Prod.ext rfl (funext fun i => ?_)
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
          omega
        · exact ih.tail ⟨lift f, List.mem_append_left _ (List.mem_map_of_mem hf),
            by simp [lift, src], guard, rfl⟩
    refine ⟨(c.1.castSucc, c.2), run path, ?_⟩
    obtain ⟨s, mem, le⟩ := cover
    exact ⟨s, by simpa [split] using mem, le⟩
  intro u
  refine Set.ext fun x => ⟨win_mem_up incl, fun ⟨r, hr', le⟩ => ?_⟩
  cases u using Fin.lastCases with
  | cast v =>
    simp only [splitFamily, Fin.lastCases_castSucc] at hr'
    exact sim (win_of_up hx ⟨r, hr', le⟩)
  | last =>
    simp only [splitFamily, Fin.lastCases_last] at hr'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr'
    have w : Win (split S e rest) e.dst.castSucc (x - 0 + e.b) :=
      sim (win_of_up hx ⟨t, ht, fun i => by
        have := le i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
        omega⟩)
    exact (win_iff (S := split S e rest) _ _).2 (Or.inr ⟨⟨Fin.last S.n, e.dst.castSucc, 0, e.b⟩,
      List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl,
      fun _ => Nat.zero_le _, w⟩)

/-- Guard splitting keeps the winning set at each original control. -/
theorem winSet_split {C : Fin S.n → List (Vec d)} (hx : Exact S C) {e : Edge S.n d}
    (he : e ∈ S.edges) {rest : List (Edge S.n d)} (hr : ∀ f ∈ rest, f ∈ S.edges)
    (hall : ∀ f ∈ S.edges, f = e ∨ f ∈ rest) (v : Fin S.n) :
    WinSet (split S e rest) v.castSucc = WinSet S v := by
  rw [split_exact hx he hr hall, hx v]
  ext x
  simp only [Up, splitFamily, Fin.lastCases_castSucc, Set.mem_setOf_eq]

end Minerva.Experiments.FutureEvidence.VectorGuardEdge

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.Exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.Exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.Dominated' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.Dominated

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.extend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.extend

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.upperIncl_of_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.upperIncl_of_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.win_extend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.win_extend

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.exact_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.exact_extend

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.winSet_extend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.winSet_extend

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.highGuard' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.highGuard

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.dominated_highGuard' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.dominated_highGuard

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.exact_highGuard_widthK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.exact_highGuard_widthK

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.twoLoop_highGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.twoLoop_highGuard

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.lift

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.split

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.splitFamily' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.splitFamily

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.split_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.split_exact

/-- info: 'Minerva.Experiments.FutureEvidence.VectorGuardEdge.winSet_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorGuardEdge.winSet_split
