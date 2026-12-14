import Minerva.Process.Cubes.Euler

/-! # Vector systems: simplicial vertices of chordal graphs

## The question

A checker decides chordality of a pair graph by removing simplicial vertices greedily;
`chord_of_elimination` (`Euler`) proves that success certifies a chord in every long cycle. Is
failure a refutation: in a graph where every cycle of length at least four has a chord, does every
nonempty finite set of vertices have a simplicial vertex?

## What the module owns

* `InnerWalk R P s t m w`: a walk `w 0, ..., w m` from `s` to `t` whose inner letters satisfy
  `P`. `IsSimplicial R V x`: the neighbours of `x` in `V` are pairwise adjacent.
* `exists_simplicial`, `exists_simplicial_away`, `exists_elimination`; for pair graphs,
  `chordalAt_simplicial`, `chordalAt_iff_elimination`.

## The answer

Yes: this is Dirac's theorem (1961), `exists_simplicial`. So greedy elimination never stops early
on a chordal graph, and a finite graph is chordal iff it has a perfect elimination order
(`exists_elimination`, Fulkerson and Gross 1965). Both are named here, not cited.

The proof is by strong induction on `V`, of a stronger form (`exists_simplicial_away`): for every
`v ∈ V` not adjacent to all other vertices of `V`, some simplicial vertex of `V` is neither `v`
nor adjacent to `v`. Let `W` be the vertices of `V` other than `v` and not adjacent to it, `C` the
component in `W` of a vertex of `W`, and `T` the vertices of `V` outside `C` with a neighbour in
`C`; then `T` lies in the neighbourhood of `v`.

* `T` is a clique. Two non-adjacent vertices of `T` are joined by a least walk through `C`, which
  repeats no letter and has no chord (`innerWalk_least`, by skipping, `innerWalk_skip`); closed
  through `v` it is a cycle of `chord_of_cycle` (`ChordalStep`) with no chord
  (`adj_of_innerWalk`).
* If every vertex of `T` is adjacent to every vertex of `C`, a simplicial vertex of `C` is
  simplicial in `V`. Otherwise some `s ∈ T` misses a vertex of `C`, and the induction on the
  smaller set `C ∪ T`, away from `s`, gives a simplicial vertex in `C`, simplicial in `V`.

## Not claimed

* No algorithm is verified here.
-/
namespace Minerva.Process.Cubes

open Relation

section Graph

variable {α : Type*} {R : α → α → Prop}

/-- A walk `w 0, ..., w m` from `s` to `t` whose inner letters satisfy `P`. -/
def InnerWalk (R : α → α → Prop) (P : α → Prop) (s t : α) (m : ℕ) (w : ℕ → α) : Prop :=
  w 0 = s ∧ w m = t ∧ (∀ l < m, R (w l) (w (l + 1))) ∧ ∀ l, 0 < l → l < m → P (w l)

/-- The neighbours of `x` in `V` are pairwise adjacent. -/
def IsSimplicial (R : α → α → Prop) (V : Finset α) (x : α) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, R x a → R x b → a ≠ b → R a b

/-- Skipping the `d` letters after place `i` of a walk. -/
theorem innerWalk_skip {P : α → Prop} {s t : α} {m : ℕ} {w : ℕ → α}
    (hw : InnerWalk R P s t m w) {i d : ℕ} (hid : i + d ≤ m)
    (hlink : i + d < m → R (w i) (w (i + d + 1))) (hend : i + d = m → w i = t) :
    InnerWalk R P s t (m - d) fun l => if l ≤ i then w l else w (l + d) := by
  obtain ⟨h0, hm, hadj, hP⟩ := hw
  refine ⟨by simp [h0], ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · rw [show m - d = i by omega]
      exact hend (by omega)
    · rw [show m - d + d = m by omega]
      exact hm
  · intro l hl
    dsimp only
    by_cases h1 : l + 1 ≤ i
    · rw [if_pos (show l ≤ i by omega), if_pos h1]
      exact hadj l (by omega)
    · by_cases h2 : l = i
      · subst h2
        rw [if_pos le_rfl, if_neg h1, show l + 1 + d = l + d + 1 by omega]
        exact hlink (by omega)
      · rw [if_neg (show ¬ l ≤ i by omega), if_neg h1, show l + 1 + d = l + d + 1 by omega]
        exact hadj _ (by omega)
  · intro l hl0 hl
    dsimp only
    split_ifs with h
    · exact hP l hl0 (by omega)
    · exact hP _ (by omega) (by omega)

/-- Extending a walk by one letter. -/
theorem innerWalk_snoc {P : α → Prop} {s x y : α} {m : ℕ} {w : ℕ → α}
    (hw : InnerWalk R P s x m w) (hx : 0 < m → P x) (hxy : R x y) :
    InnerWalk R P s y (m + 1) fun l => if l ≤ m then w l else y := by
  obtain ⟨h0, hm, hadj, hP⟩ := hw
  refine ⟨by simp [h0], ?_, ?_, ?_⟩
  · dsimp only
    rw [if_neg (show ¬ m + 1 ≤ m by omega)]
  · intro l hl
    dsimp only
    by_cases h : l + 1 ≤ m
    · rw [if_pos (show l ≤ m by omega), if_pos h]
      exact hadj l (by omega)
    · rw [if_pos (show l ≤ m by omega), if_neg h, show l = m by omega, hm]
      exact hxy
  · intro l hl0 hl
    dsimp only
    rw [if_pos (show l ≤ m by omega)]
    by_cases h : l < m
    · exact hP l hl0 h
    · rw [show l = m by omega, hm]
      exact hx (by omega)

/-- A walk from `s` through a neighbour `c` of `s` along a path that stays in `P`. -/
theorem innerWalk_of_reach {P : α → Prop} {Q : α → α → Prop}
    (hQ : ∀ a b, P a → Q a b → R a b ∧ P b) {s c x : α} (hsc : R s c) (hc : P c)
    (h : ReflTransGen Q c x) : ∃ m w, InnerWalk R P s x (m + 1) w ∧ P x := by
  induction h with
  | refl =>
    refine ⟨0, _, innerWalk_snoc (m := 0) (w := fun _ => s)
      ⟨rfl, rfl, fun l hl => absurd hl (by omega), fun l _ h1 => absurd h1 (by omega)⟩
      (fun h => absurd h (by omega)) hsc, hc⟩
  | tail _ hbx ih =>
    obtain ⟨m, w, hw, hb⟩ := ih
    obtain ⟨hR, hx⟩ := hQ _ _ hb hbx
    exact ⟨m + 1, _, innerWalk_snoc hw (fun _ => hb) hR, hx⟩

/-- A least walk repeats no letter and has no chord. -/
theorem innerWalk_least {P : α → Prop} {s t : α} {m : ℕ} {w : ℕ → α}
    (hw : InnerWalk R P s t m w) (hmin : ∀ m' < m, ∀ w', ¬ InnerWalk R P s t m' w') :
    (∀ i j, i < j → j ≤ m → w i ≠ w j) ∧ ∀ i j, i + 2 ≤ j → j ≤ m → ¬ R (w i) (w j) := by
  refine ⟨fun i j hij hjm e => ?_, fun i j hij hjm hR => ?_⟩
  · refine hmin (m - (j - i)) (by omega) _ (innerWalk_skip hw (i := i) (d := j - i) (by omega)
      (fun h => ?_) (fun h => ?_))
    · rw [e, show i + (j - i) + 1 = j + 1 by omega]
      exact hw.2.2.1 j (by omega)
    · rw [e, show j = m by omega]
      exact hw.2.1
  · refine hmin (m - (j - i - 1)) (by omega) _ (innerWalk_skip hw (i := i) (d := j - i - 1)
      (by omega) (fun _ => ?_) (fun h => absurd h (by omega)))
    rw [show i + (j - i - 1) + 1 = j by omega]
    exact hR

/-- In a chordal graph, two neighbours of `v` joined by a walk whose inner letters avoid `v`
and its neighbours are adjacent. -/
theorem adj_of_innerWalk (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    {P : α → Prop} {v s t : α} (hP : ∀ x, P x → x ≠ v ∧ ¬ R v x) (hvs : R v s) (hvt : R v t)
    (hst : s ≠ t) (hex : ∃ m w, InnerWalk R P s t m w) : R s t := by
  classical
  by_contra hR
  obtain ⟨m, ⟨w, hw⟩, hmin⟩ : ∃ m, (∃ w, InnerWalk R P s t m w) ∧
      ∀ m' < m, ∀ w', ¬ InnerWalk R P s t m' w' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m' hm' w' h => Nat.find_min hex hm' ⟨w', h⟩⟩
  obtain ⟨hinj, hfar⟩ := innerWalk_least hw hmin
  obtain ⟨h0, hm, hadj, hin⟩ := hw
  have hm0 : m ≠ 0 := fun e => by
    subst e
    exact hst (h0.symm.trans hm)
  have hm1 : m ≠ 1 := fun e => by
    subst e
    have h01 : R (w 0) (w 1) := hadj 0 (by omega)
    rw [h0, hm] at h01
    exact hR h01
  have hvw : ∀ l, l ≤ m → v ≠ w l := by
    intro l hl e
    by_cases hl0 : l = 0
    · rw [hl0, h0] at e
      rw [← e] at hvs
      exact hirr v hvs
    by_cases hlm : l = m
    · rw [hlm, hm] at e
      rw [← e] at hvt
      exact hirr v hvt
    exact (hP _ (hin l (by omega) (by omega))).1 e.symm
  obtain ⟨a, b, hab, hb, hout, hRab⟩ := chord_of_cycle hsym hch
    (fun l => if l = 0 then v else w (l - 1)) (m + 2) (by omega)
    (fun a b hab hb => by
      by_cases ha0 : a = 0
      · rw [if_pos ha0, if_neg (show ¬ b = 0 by omega)]
        exact hvw _ (by omega)
      · rw [if_neg ha0, if_neg (show ¬ b = 0 by omega)]
        exact hinj _ _ (by omega) (by omega))
    (fun l hl => by
      by_cases hl0 : l = 0
      · rw [if_pos hl0, if_neg (show ¬ l + 1 = 0 by omega), show l + 1 - 1 = 0 by omega, h0]
        exact hvs
      · rw [if_neg hl0, if_neg (show ¬ l + 1 = 0 by omega),
          show l + 1 - 1 = l - 1 + 1 by omega]
        exact hadj _ (by omega))
    (by
      show R (if m + 2 - 1 = 0 then v else w (m + 2 - 1 - 1))
        (if (0 : ℕ) = 0 then v else w (0 - 1))
      rw [if_neg (show ¬ m + 2 - 1 = 0 by omega), if_pos rfl, show m + 2 - 1 - 1 = m by omega,
        hm]
      exact hsym _ _ hvt)
  by_cases ha0 : a = 0
  · rw [if_pos ha0, if_neg (show ¬ b = 0 by omega)] at hRab
    exact (hP _ (hin (b - 1) (by omega) (by omega))).2 hRab
  · rw [if_neg ha0, if_neg (show ¬ b = 0 by omega)] at hRab
    exact hfar _ _ (by omega) (by omega) hRab

/-- A set with no two distinct non-adjacent vertices has every vertex simplicial; otherwise the
stronger form gives one. -/
theorem exists_simplicial_of_away {V : Finset α}
    (h : ∀ v ∈ V, (∃ w ∈ V, w ≠ v ∧ ¬ R v w) → ∃ x ∈ V, IsSimplicial R V x)
    (hV : V.Nonempty) : ∃ x ∈ V, IsSimplicial R V x := by
  by_cases hex : ∃ v ∈ V, ∃ w ∈ V, w ≠ v ∧ ¬ R v w
  · obtain ⟨v, hv, hw⟩ := hex
    exact h v hv hw
  · push Not at hex
    obtain ⟨x, hx⟩ := hV
    exact ⟨x, hx, fun a ha b hb _ _ hab => hex a ha b hb hab.symm⟩

/-- The stronger form, by strong induction on the vertex set. -/
theorem exists_simplicial_away_aux (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (V : Finset α) : ∀ v ∈ V, (∃ w ∈ V, w ≠ v ∧ ¬ R v w) →
      ∃ x ∈ V, x ≠ v ∧ ¬ R v x ∧ IsSimplicial R V x := by
  classical
  induction V using Finset.strongInduction with
  | H V ih =>
  intro v hv hw
  obtain ⟨w₀, hw₀V, hw₀v, hvw₀⟩ := hw
  have ex : ∀ U ⊂ V, U.Nonempty → ∃ x ∈ U, IsSimplicial R U x := fun U hU hne =>
    exists_simplicial_of_away (fun u hu hw => by
      obtain ⟨x, hx, -, -, hs⟩ := ih U hU u hu hw
      exact ⟨x, hx, hs⟩) hne
  -- `W`: the vertices away from `v`; `C`: the component of `w₀` in `W`; `T`: its boundary.
  obtain ⟨W, hW⟩ : ∃ W : Finset α, ∀ x, x ∈ W ↔ x ∈ V ∧ x ≠ v ∧ ¬ R v x :=
    ⟨V.filter fun x => x ≠ v ∧ ¬ R v x, fun _ => Finset.mem_filter⟩
  obtain ⟨Rw, hRw⟩ : ∃ Q : α → α → Prop, ∀ a b, Q a b ↔ R a b ∧ a ∈ W ∧ b ∈ W :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset α, ∀ x, x ∈ C ↔ x ∈ W ∧ ReflTransGen Rw w₀ x :=
    ⟨W.filter fun x => ReflTransGen Rw w₀ x, fun _ => Finset.mem_filter⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset α, ∀ x, x ∈ T ↔ x ∈ V ∧ x ∉ C ∧ ∃ c ∈ C, R x c :=
    ⟨V.filter fun x => x ∉ C ∧ ∃ c ∈ C, R x c, fun _ => Finset.mem_filter⟩
  have hCv : ∀ x ∈ C, x ∈ V ∧ x ≠ v ∧ ¬ R v x := fun x hx => (hW x).1 ((hC x).1 hx).1
  have hw₀C : w₀ ∈ C := (hC w₀).2 ⟨(hW w₀).2 ⟨hw₀V, hw₀v, hvw₀⟩, ReflTransGen.refl⟩
  have hclosed : ∀ a b, a ∈ C → Rw a b → R a b ∧ b ∈ C := fun a b ha hab =>
    ⟨((hRw a b).1 hab).1, (hC b).2 ⟨((hRw a b).1 hab).2.2, ((hC a).1 ha).2.tail hab⟩⟩
  have hTv : ∀ x ∈ T, R v x := by
    intro x hx
    obtain ⟨hxV, hxC, c, hc, hxc⟩ := (hT x).1 hx
    by_contra hvx
    have hxv : x ≠ v := fun e => (hCv c hc).2.2 (by rw [← e]; exact hxc)
    have hxW : x ∈ W := (hW x).2 ⟨hxV, hxv, hvx⟩
    exact hxC (hclosed c x hc ((hRw c x).2 ⟨hsym _ _ hxc, ((hC c).1 hc).1, hxW⟩)).2
  have hRwsymm : ∀ a b, Rw a b → Rw b a := fun a b h => by
    obtain ⟨h1, h2, h3⟩ := (hRw a b).1 h
    exact (hRw b a).2 ⟨hsym _ _ h1, h3, h2⟩
  have hrev : ∀ a b, ReflTransGen Rw a b → ReflTransGen Rw b a := fun a b h => by
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ReflTransGen.head (hRwsymm _ _ hbc) ih
  have hclique : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → R s t := by
    intro s hs t ht hst
    obtain ⟨-, -, c, hc, hsc⟩ := (hT s).1 hs
    obtain ⟨-, -, c', hc', htc'⟩ := (hT t).1 ht
    have hcc' : ReflTransGen Rw c c' := (hrev _ _ ((hC c).1 hc).2).trans ((hC c').1 hc').2
    obtain ⟨m, w, hw, hP⟩ := innerWalk_of_reach (P := (· ∈ C)) hclosed hsc hc hcc'
    exact adj_of_innerWalk hsym hirr hch (P := (· ∈ C)) (v := v) (fun x hx => (hCv x hx).2)
      (hTv s hs) (hTv t ht) hst ⟨_, _, innerWalk_snoc hw (fun _ => hP) (hsym _ _ htc')⟩
  have hTV : ∀ x ∈ T, x ∈ V ∧ x ≠ v := fun x hx =>
    ⟨((hT x).1 hx).1, fun e => by
      have h := hTv x hx
      rw [e] at h
      exact hirr _ h⟩
  have hNC : ∀ x ∈ C, ∀ a ∈ V, R x a → a ∈ C ∪ T := by
    intro x hx a ha hxa
    by_cases haC : a ∈ C
    · exact Finset.mem_union_left _ haC
    · exact Finset.mem_union_right _ ((hT a).2 ⟨ha, haC, x, hx, hsym _ _ hxa⟩)
  have hsub : C ∪ T ⊆ V := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact (hCv x h).1
    · exact (hTV x h).1
  have hHV : C ∪ T ⊂ V := by
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨v, hv, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · exact (hCv v h).2.1 rfl
    · exact (hTV v h).2 rfl
  have hCV : C ⊂ V := Finset.ssubset_of_subset_of_ssubset Finset.subset_union_left hHV
  suffices ∃ x ∈ C, IsSimplicial R V x by
    obtain ⟨x, hx, hs⟩ := this
    exact ⟨x, (hCv x hx).1, (hCv x hx).2.1, (hCv x hx).2.2, hs⟩
  by_cases hA : ∀ s ∈ T, ∀ c ∈ C, R s c
  · -- `T` is joined to all of `C`: a simplicial vertex of `C` is simplicial in `V`.
    obtain ⟨x, hxC, hxs⟩ := ex C hCV ⟨w₀, hw₀C⟩
    refine ⟨x, hxC, fun a ha b hb hxa hxb hab => ?_⟩
    rcases Finset.mem_union.1 (hNC x hxC a ha hxa) with haC | haT <;>
      rcases Finset.mem_union.1 (hNC x hxC b hb hxb) with hbC | hbT
    · exact hxs a haC b hbC hxa hxb hab
    · exact hsym _ _ (hA b hbT a haC)
    · exact hA a haT b hbC
    · exact hclique a haT b hbT hab
  · -- Some `s ∈ T` misses a vertex of `C`: induction on `C ∪ T` away from `s`.
    push Not at hA
    obtain ⟨s, hsT, c, hcC, hsc⟩ := hA
    have hsC : s ∉ C := ((hT s).1 hsT).2.1
    obtain ⟨x, hxH, hxs, hsx, hxsimp⟩ := ih (C ∪ T) hHV s (Finset.mem_union_right _ hsT)
      ⟨c, Finset.mem_union_left _ hcC, fun e => hsC (by rw [← e]; exact hcC), hsc⟩
    have hxC : x ∈ C := by
      rcases Finset.mem_union.1 hxH with h | h
      · exact h
      · exact absurd (hclique s hsT x h (Ne.symm hxs)) hsx
    exact ⟨x, hxC, fun a ha b hb hxa hxb hab =>
      hxsimp a (hNC x hxC a ha hxa) b (hNC x hxC b hb hxb) hxa hxb hab⟩

/-- A perfect elimination order of a finite vertex set, by removing a simplicial vertex. -/
theorem exists_elimination_aux [DecidableEq α]
    (hsimp : ∀ V : Finset α, V.Nonempty → ∃ x ∈ V, IsSimplicial R V x) :
    ∀ (n : ℕ) (V : Finset α), V.card = n →
      ∃ rank : α → ℕ, (∀ a ∈ V, ∀ b ∈ V, rank a = rank b → a = b) ∧
        ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, R v a → R v b → rank v < rank a → rank v < rank b →
          a ≠ b → R a b := by
  intro n
  induction n with
  | zero =>
    intro V hV
    rw [Finset.card_eq_zero.1 hV]
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro V hV
    obtain ⟨x, hxV, hx⟩ := hsimp V (Finset.card_pos.1 (by omega))
    obtain ⟨r, hinj, hr⟩ := ih (V.erase x) (by simp [Finset.card_erase_of_mem hxV, hV])
    refine ⟨fun y => if y = x then 0 else r y + 1, fun a ha b hb e => ?_,
      fun u hu a ha b hb hua hub hra hrb hab => ?_⟩
    · dsimp only at e
      by_cases hax : a = x <;> by_cases hbx : b = x
      · rw [hax, hbx]
      · rw [if_pos hax, if_neg hbx] at e
        omega
      · rw [if_neg hax, if_pos hbx] at e
        omega
      · rw [if_neg hax, if_neg hbx] at e
        exact hinj a (Finset.mem_erase.2 ⟨hax, ha⟩) b (Finset.mem_erase.2 ⟨hbx, hb⟩)
          (by omega)
    · dsimp only at hra hrb
      by_cases hux : u = x
      · subst hux
        exact hx a ha b hb hua hub hab
      have hax : a ≠ x := fun e => by
        rw [if_pos e] at hra
        omega
      have hbx : b ≠ x := fun e => by
        rw [if_pos e] at hrb
        omega
      rw [if_neg hux, if_neg hax] at hra
      rw [if_neg hux, if_neg hbx] at hrb
      exact hr u (Finset.mem_erase.2 ⟨hux, hu⟩) a (Finset.mem_erase.2 ⟨hax, ha⟩) b
        (Finset.mem_erase.2 ⟨hbx, hb⟩) hua hub (by omega) (by omega) hab

end Graph

/-- Dirac (1961). In a graph where every cycle of length at least four has a chord, every
nonempty finite set of vertices has a vertex whose neighbours in the set are pairwise
adjacent. -/
theorem exists_simplicial {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (V : Finset α) (hV : V.Nonempty) :
    ∃ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, R v a → R v b → a ≠ b → R a b :=
  exists_simplicial_of_away (fun v hv hw => by
    obtain ⟨x, hx, -, -, hs⟩ := exists_simplicial_away_aux hsym hirr hch V v hv hw
    exact ⟨x, hx, hs⟩) hV

/-- The stronger form used in the induction: away from any vertex that is not adjacent to all
others. -/
theorem exists_simplicial_away {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j))
    (V : Finset α) (v : α) (hv : v ∈ V) (hw : ∃ w ∈ V, w ≠ v ∧ ¬ R v w) :
    ∃ x ∈ V, x ≠ v ∧ ¬ R v x ∧ ∀ a ∈ V, ∀ b ∈ V, R x a → R x b → a ≠ b → R a b :=
  exists_simplicial_away_aux hsym hirr hch V v hv hw

/-- Fulkerson and Gross (1965), the converse of `chord_of_elimination`: a finite graph where
every cycle of length at least four has a chord has a perfect elimination order. -/
theorem exists_elimination {α : Type*} [DecidableEq α] [Fintype α] {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hch : ∀ (n : ℕ) (c : Fin (n + 4) → α), Function.Injective c →
      (∀ i : Fin (n + 4), R (c i) (c (i + 1))) →
        ∃ i j : Fin (n + 4), j ≠ i ∧ j ≠ i + 1 ∧ i ≠ j + 1 ∧ R (c i) (c j)) :
    ∃ rank : α → ℕ, Function.Injective rank ∧
      ∀ v a b, R v a → R v b → rank v < rank a → rank v < rank b → a ≠ b → R a b := by
  obtain ⟨rank, hinj, hr⟩ := exists_elimination_aux
    (fun V hV => exists_simplicial hsym hirr hch V hV) _ Finset.univ rfl
  exact ⟨rank, fun a b e => hinj a (Finset.mem_univ _) b (Finset.mem_univ _) e,
    fun v a b => hr v (Finset.mem_univ _) a (Finset.mem_univ _) b (Finset.mem_univ _)⟩

variable {Θ : Type*} [DecidableEq Θ]

/-- Greedy elimination does not stop early: at a chordal pair graph every nonempty set of
threads has a simplicial one. -/
theorem chordalAt_simplicial (S : VSys Θ) (h : ChordalAt S) (V : Finset Θ) (hV : V.Nonempty) :
    ∃ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, PairAdj S v a → PairAdj S v b → a ≠ b → PairAdj S a b :=
  exists_simplicial (R := PairAdj S) (fun _ _ h => pairAdj_symm h) (fun _ h => h.1 rfl)
    h V hV

/-- The pair graph at the origin is chordal iff it has a perfect elimination order. -/
theorem chordalAt_iff_elimination [Fintype Θ] (S : VSys Θ) :
    ChordalAt S ↔ ∃ rank : Θ → ℕ, Function.Injective rank ∧
      ∀ v a b, PairAdj S v a → PairAdj S v b → rank v < rank a → rank v < rank b → a ≠ b →
        PairAdj S a b :=
  ⟨fun h => exists_elimination (R := PairAdj S) (fun _ _ h => pairAdj_symm h)
      (fun _ h => h.1 rfl) h,
    fun ⟨rank, hinj, hs⟩ => chordalAt_of_elimination S rank hinj hs⟩

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.innerWalk_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.innerWalk_skip

/-- info: 'Minerva.Process.Cubes.innerWalk_snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.innerWalk_snoc

/-- info: 'Minerva.Process.Cubes.innerWalk_of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.innerWalk_of_reach

/-- info: 'Minerva.Process.Cubes.innerWalk_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.innerWalk_least

/-- info: 'Minerva.Process.Cubes.adj_of_innerWalk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.adj_of_innerWalk

/-- info: 'Minerva.Process.Cubes.exists_simplicial_of_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_simplicial_of_away

/-- info: 'Minerva.Process.Cubes.exists_simplicial_away_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_simplicial_away_aux

/-- info: 'Minerva.Process.Cubes.exists_elimination_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_elimination_aux

/-- info: 'Minerva.Process.Cubes.exists_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_simplicial

/-- info: 'Minerva.Process.Cubes.exists_simplicial_away' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_simplicial_away

/-- info: 'Minerva.Process.Cubes.exists_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_elimination

/-- info: 'Minerva.Process.Cubes.chordalAt_simplicial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordalAt_simplicial

/-- info: 'Minerva.Process.Cubes.chordalAt_iff_elimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.chordalAt_iff_elimination
