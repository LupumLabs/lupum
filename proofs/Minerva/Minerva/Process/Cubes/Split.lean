import Minerva.Process.Cubes.Local

/-!
# Vector systems: run classes factor over a cut thread

## The question

The threads are covered by two sets `X` and `Y` with at most one thread in common, and a vector is
legal iff its two parts are. Are the classes of runs to a target the pairs of classes of the two
parts, and is a target reached iff both of its parts are?

## What the module owns

* `mask X x` (the part of `x` on `X`, the other threads at 0), `VSys.restrict S X` (the system on
  the threads of `X`) and `Splits S X Y` (legality is decided on the two parts).
* `classes_split`: the classes to `t` are counted by the product of the classes of the parts to
  the parts of `t`. `reached_split`: `t` is reached iff both parts are.

`proj X r` is the subword of the steps of `r` on `X`; its vector is `mask X (vec r)`.

* Runs. A word is a run iff its two subwords are (`isRun_proj`, `isRun_of_proj`); a flip projects
  on a part to a flip or to nothing (`flips_proj`).
* Exchanges. Two steps are independent if they are not both on `X` and not both on `Y`. Exchanging
  two adjacent independent steps keeps both subwords, so between runs it is a flip
  (`exchs_flips`). Two words with the same subwords are joined by exchanges (`exchs_of_proj`;
  this needs only the cover).
* Lifting. In a word whose subword on `X` has the adjacent steps `i j`, the steps between them are
  off `X`; one of `i`, `j` is off `Y` (the cut), so exchanges make them adjacent
  (`exchs_adjacent`), and a flip of the part lifts to flips of `S` keeping the subword on `Y`
  (`lift_flips`).
* Merging. Words on `X` and on `Y` with the same number of common steps are the subwords of one
  word (`exists_merge`); by the run criterion it is a run when they are (`merge_run`).

So the pair of part classes is a bijection on classes (`classPair_bijective`).

## Not claimed

* Any factorization over two parts with two or more common threads.
-/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-- The part of a vector on `X`; the other threads at 0. -/
def mask (X : Finset Θ) (x : Θ → ℕ) : Θ → ℕ := fun i => if i ∈ X then x i else 0

/-- The system on the threads of `X`: the others do not move. -/
def VSys.restrict (S : VSys Θ) (X : Finset Θ) : VSys Θ :=
  ⟨fun x => (∀ i, i ∉ X → x i = 0) ∧ S.legal x⟩

/-- Legality is decided on the two parts. -/
def Splits (S : VSys Θ) (X Y : Finset Θ) : Prop :=
  ∀ x, S.legal x ↔ S.legal (mask X x) ∧ S.legal (mask Y x)

/-! ## Subwords -/

/-- The subword of the steps on `X`. -/
def proj (X : Finset Θ) (r : List Θ) : List Θ := r.filter fun i => decide (i ∈ X)

theorem proj_append (X : Finset Θ) (u v : List Θ) : proj X (u ++ v) = proj X u ++ proj X v :=
  List.filter_append ..

theorem proj_cons_of_mem {X : Finset Θ} {a : Θ} (l : List Θ) (h : a ∈ X) :
    proj X (a :: l) = a :: proj X l :=
  List.filter_cons_of_pos (by simpa using h)

theorem proj_cons_of_not_mem {X : Finset Θ} {a : Θ} (l : List Θ) (h : a ∉ X) :
    proj X (a :: l) = proj X l :=
  List.filter_cons_of_neg (by simpa using h)

theorem mem_proj {X : Finset Θ} {a : Θ} {l : List Θ} : a ∈ proj X l ↔ a ∈ l ∧ a ∈ X := by
  simp [proj]

theorem proj_eq_nil_iff {X : Finset Θ} {l : List Θ} : proj X l = [] ↔ ∀ a ∈ l, a ∉ X := by
  simp [proj]

theorem proj_eq_self {X : Finset Θ} {l : List Θ} (h : ∀ a ∈ l, a ∈ X) : proj X l = l :=
  List.filter_eq_self.mpr fun a ha => by simpa using h a ha

/-- Exchanging two adjacent steps not both on `Z` keeps the subword on `Z`. -/
theorem proj_swap {Z : Finset Θ} {i j : Θ} (h : ¬ (i ∈ Z ∧ j ∈ Z)) (u w : List Θ) :
    proj Z (u ++ i :: j :: w) = proj Z (u ++ j :: i :: w) := by
  rw [proj_append, proj_append]
  congr 1
  by_cases hi : i ∈ Z
  · have hj : j ∉ Z := fun hj => h ⟨hi, hj⟩
    rw [proj_cons_of_mem _ hi, proj_cons_of_not_mem _ hj, proj_cons_of_not_mem _ hj,
      proj_cons_of_mem _ hi]
  · by_cases hj : j ∈ Z
    · rw [proj_cons_of_not_mem _ hi, proj_cons_of_mem _ hj, proj_cons_of_mem _ hj,
        proj_cons_of_not_mem _ hi]
    · rw [proj_cons_of_not_mem _ hi, proj_cons_of_not_mem _ hj, proj_cons_of_not_mem _ hj,
        proj_cons_of_not_mem _ hi]

theorem vec_proj (X : Finset Θ) (r : List Θ) : vec (proj X r) = mask X (vec r) := by
  funext i
  simp only [vec, proj, mask]
  split_ifs with hi
  · exact List.count_filter (by simpa using hi)
  · exact List.count_eq_zero_of_not_mem fun h => hi (by simpa using (List.mem_filter.mp h).2)

/-- A prefix of a subword is the subword of a prefix. -/
theorem exists_prefix_of_proj {X : Finset Θ} {r p : List Θ} (h : p <+: proj X r) :
    ∃ u, u <+: r ∧ proj X u = p := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨l₁, l₂, rfl, h1, -⟩ := List.filter_eq_append_iff.mp hv.symm
  exact ⟨l₁, List.prefix_append _ _, h1⟩

/-! ## Runs and their subwords -/

section Runs

variable {S : VSys Θ}

theorem splits_left {X Y : Finset Θ} (h : Splits S X Y) (x : Θ → ℕ) (hx : S.legal x) :
    S.legal (mask X x) :=
  ((h x).mp hx).1

theorem splits_right {X Y : Finset Θ} (h : Splits S X Y) (x : Θ → ℕ) (hx : S.legal x) :
    S.legal (mask Y x) :=
  ((h x).mp hx).2

theorem splits_symm {X Y : Finset Θ} (h : Splits S X Y) : Splits S Y X :=
  fun x => (h x).trans and_comm

theorem isRun_of_restrict {X : Finset Θ} {a : List Θ} (h : IsRun (S.restrict X) a) : IsRun S a :=
  fun u hu => (h u hu).2

/-- The subword of a run on a part is a run of the part. -/
theorem isRun_proj {X : Finset Θ} (hm : ∀ x, S.legal x → S.legal (mask X x)) {r : List Θ}
    (hr : IsRun S r) : IsRun (S.restrict X) (proj X r) := by
  intro p hp
  obtain ⟨u, hu, rfl⟩ := exists_prefix_of_proj ((List.mem_inits _ _).mp hp)
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [vec_proj]
    simp [mask, hi]
  · rw [vec_proj]
    exact hm _ (hr u ((List.mem_inits _ _).mpr hu))

/-- A word whose two subwords are runs is a run. -/
theorem isRun_of_proj {X Y : Finset Θ} (h : Splits S X Y) {r : List Θ}
    (hx : IsRun S (proj X r)) (hy : IsRun S (proj Y r)) : IsRun S r := by
  intro u hu
  have hu' := (List.mem_inits _ _).mp hu
  refine (h (vec u)).mpr ⟨?_, ?_⟩
  · rw [← vec_proj]
    exact hx _ ((List.mem_inits _ _).mpr (hu'.filter _))
  · rw [← vec_proj]
    exact hy _ ((List.mem_inits _ _).mpr (hu'.filter _))

/-- A flip projects on a part to a flip or to nothing. -/
theorem flips_proj {X : Finset Θ} (hm : ∀ x, S.legal x → S.legal (mask X x)) {a b : List Θ}
    (hf : Flip S a b) : Flips (S.restrict X) (proj X a) (proj X b) := by
  cases hf with
  | mk u w i j hij h1 h2 =>
    by_cases hX : i ∈ X ∧ j ∈ X
    · have e1 : proj X (u ++ i :: j :: w) = proj X u ++ i :: j :: proj X w := by
        rw [proj_append, proj_cons_of_mem _ hX.1, proj_cons_of_mem _ hX.2]
      have e2 : proj X (u ++ j :: i :: w) = proj X u ++ j :: i :: proj X w := by
        rw [proj_append, proj_cons_of_mem _ hX.2, proj_cons_of_mem _ hX.1]
      have r1 := isRun_proj hm h1
      have r2 := isRun_proj hm h2
      rw [e1] at r1 ⊢
      rw [e2] at r2 ⊢
      exact ReflTransGen.single (Flip.mk _ _ i j hij r1 r2)
    · have e := proj_swap hX u w
      rw [e]

end Runs

/-! ## Exchanges of independent steps -/

/-- Two steps not both on `X` and not both on `Y`. -/
def Indep (X Y : Finset Θ) (i j : Θ) : Prop := ¬ (i ∈ X ∧ j ∈ X) ∧ ¬ (i ∈ Y ∧ j ∈ Y)

/-- Exchange of two adjacent independent steps. -/
inductive Exch (X Y : Finset Θ) : List Θ → List Θ → Prop
  | mk (u w : List Θ) (i j : Θ) : Indep X Y i j → Exch X Y (u ++ i :: j :: w) (u ++ j :: i :: w)

abbrev Exchs (X Y : Finset Θ) : List Θ → List Θ → Prop := ReflTransGen (Exch X Y)

section Exchanges

variable {X Y : Finset Θ}

omit [DecidableEq Θ] in
theorem indep_symm {i j : Θ} (h : Indep X Y i j) : Indep X Y j i :=
  ⟨fun h' => h.1 ⟨h'.2, h'.1⟩, fun h' => h.2 ⟨h'.2, h'.1⟩⟩

omit [DecidableEq Θ] in
theorem indep_comm {i j : Θ} (h : Indep Y X i j) : Indep X Y i j := ⟨h.2, h.1⟩

omit [DecidableEq Θ] in
theorem exch_symm {a b : List Θ} (h : Exch X Y a b) : Exch X Y b a := by
  cases h with
  | mk u w i j hij => exact Exch.mk u w j i (indep_symm hij)

omit [DecidableEq Θ] in
theorem exchs_symm {a b : List Θ} (h : Exchs X Y a b) : Exchs X Y b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ he ih => exact ReflTransGen.head (exch_symm he) ih

omit [DecidableEq Θ] in
theorem exch_congr (z z' : List Θ) {a b : List Θ} (h : Exch X Y a b) :
    Exch X Y (z ++ a ++ z') (z ++ b ++ z') := by
  cases h with
  | mk u w i j hij =>
    have := Exch.mk (X := X) (Y := Y) (z ++ u) (w ++ z') i j hij
    simpa using this

omit [DecidableEq Θ] in
theorem exchs_congr (z z' : List Θ) {a b : List Θ} (h : Exchs X Y a b) :
    Exchs X Y (z ++ a ++ z') (z ++ b ++ z') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ he ih => exact ih.tail (exch_congr z z' he)

theorem exch_proj {a b : List Θ} (h : Exch X Y a b) : proj X a = proj X b ∧ proj Y a = proj Y b := by
  cases h with
  | mk u w i j hij => exact ⟨proj_swap hij.1 u w, proj_swap hij.2 u w⟩

theorem exchs_proj {a b : List Θ} (h : Exchs X Y a b) :
    proj X a = proj X b ∧ proj Y a = proj Y b := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ he ih => exact ⟨ih.1.trans (exch_proj he).1, ih.2.trans (exch_proj he).2⟩

omit [DecidableEq Θ] in
/-- A step independent of every step of `p` moves to the left of `p`. -/
theorem move_left {a : Θ} : ∀ {p : List Θ}, (∀ b ∈ p, Indep X Y b a) →
    Exchs X Y (p ++ [a]) (a :: p)
  | [], _ => ReflTransGen.refl
  | b :: p, h => by
    have ih := exchs_congr [b] [] (move_left (p := p) fun c hc => h c (List.mem_cons_of_mem _ hc))
    simp only [List.singleton_append, List.append_nil] at ih
    exact ih.tail (by simpa using Exch.mk (X := X) (Y := Y) [] p b a (h b (List.mem_cons_self ..)))

/-- Peeling the first step `a ∈ X` of a word with the subwords of `w'`. -/
theorem split_first {a : Θ} {w' w₁ : List Θ} (ha : a ∈ X)
    (hX : proj X w' = a :: proj X w₁) (hY : proj Y w' = proj Y (a :: w₁)) :
    ∃ l₁ l₂, w' = l₁ ++ a :: l₂ ∧ (∀ b ∈ l₁, Indep X Y b a) ∧
      proj X (l₁ ++ l₂) = proj X w₁ ∧ proj Y (l₁ ++ l₂) = proj Y w₁ := by
  obtain ⟨l₁, l₂, rfl, h1, -, h2⟩ := List.filter_eq_cons_iff.mp hX
  have h1' : ∀ b ∈ l₁, b ∉ X := fun b hb hbX => h1 b hb (by simpa using hbX)
  have hX1 : proj X l₁ = [] := proj_eq_nil_iff.mpr h1'
  have hX2 : proj X l₂ = proj X w₁ := h2
  have eX : proj X (l₁ ++ l₂) = proj X w₁ := by rw [proj_append, hX1, hX2, List.nil_append]
  by_cases haY : a ∈ Y
  · rw [proj_append, proj_cons_of_mem _ haY, proj_cons_of_mem _ haY] at hY
    have hY1 : proj Y l₁ = [] := by
      cases e : proj Y l₁ with
      | nil => rfl
      | cons b t =>
        rw [e] at hY
        simp only [List.cons_append, List.cons.injEq] at hY
        have hb : b ∈ proj Y l₁ := by rw [e]; exact List.mem_cons_self ..
        exact absurd (hY.1 ▸ ha) (h1' b (mem_proj.mp hb).1)
    have hY2 : proj Y l₂ = proj Y w₁ := by
      rw [hY1, List.nil_append] at hY
      exact (List.cons.inj hY).2
    refine ⟨l₁, l₂, rfl, fun b hb => ⟨fun h => h1' b hb h.1, fun h => ?_⟩, eX,
      by rw [proj_append, hY1, hY2, List.nil_append]⟩
    exact proj_eq_nil_iff.mp hY1 b hb h.1
  · rw [proj_append, proj_cons_of_not_mem _ haY, proj_cons_of_not_mem _ haY] at hY
    exact ⟨l₁, l₂, rfl, fun b hb => ⟨fun h => h1' b hb h.1, fun h => haY h.2⟩, eX,
      by rw [proj_append]; exact hY⟩

/-- Two words with the same subwords are joined by exchanges. -/
theorem exchs_of_proj (cover : ∀ i, i ∈ X ∨ i ∈ Y) :
    ∀ w w' : List Θ, proj X w' = proj X w → proj Y w' = proj Y w → Exchs X Y w' w
  | [], w', hX, hY => by
    have : w' = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
      rcases cover a with h | h
      · exact proj_eq_nil_iff.mp hX a ha h
      · exact proj_eq_nil_iff.mp hY a ha h
    subst this
    exact ReflTransGen.refl
  | a :: w₁, w', hX, hY => by
    have key : ∃ l₁ l₂, w' = l₁ ++ a :: l₂ ∧ (∀ b ∈ l₁, Indep X Y b a) ∧
        proj X (l₁ ++ l₂) = proj X w₁ ∧ proj Y (l₁ ++ l₂) = proj Y w₁ := by
      rcases cover a with ha | ha
      · exact split_first ha (by rw [hX, proj_cons_of_mem _ ha]) hY
      · obtain ⟨l₁, l₂, e, hi, h1, h2⟩ :=
          split_first (X := Y) (Y := X) ha (by rw [hY, proj_cons_of_mem _ ha]) hX
        exact ⟨l₁, l₂, e, fun b hb => indep_comm (hi b hb), h2, h1⟩
    obtain ⟨l₁, l₂, rfl, hi, h1, h2⟩ := key
    have m := exchs_congr [] l₂ (move_left hi)
    have ih := exchs_congr [a] [] (exchs_of_proj cover w₁ (l₁ ++ l₂) h1 h2)
    simp only [List.nil_append, List.append_assoc, List.cons_append, List.append_nil] at m ih
    exact m.trans ih

/-- Steps `i j` adjacent in the subword on `X`, not both on `Y`, are made adjacent by exchanges. -/
theorem exchs_adjacent {r u w : List Θ} {i j : Θ} (hX : proj X r = u ++ i :: j :: w)
    (hY : ¬ (i ∈ Y ∧ j ∈ Y)) :
    ∃ p q, Exchs X Y r (p ++ i :: j :: q) ∧ proj X p = u ∧ proj X q = w := by
  obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.filter_eq_append_iff.mp hX
  obtain ⟨s₀, r₂', rfl, hs₀, -, h3⟩ := List.filter_eq_cons_iff.mp h2
  obtain ⟨s, r₃, rfl, hs, -, h4⟩ := List.filter_eq_cons_iff.mp h3
  have hs₀' : proj X s₀ = [] := List.filter_eq_nil_iff.mpr hs₀
  have hs' : ∀ b ∈ s, b ∉ X := fun b hb hbX => hs b hb (by simpa using hbX)
  have hsX : proj X s = [] := List.filter_eq_nil_iff.mpr hs
  have h1' : proj X r₁ = u := h1
  have h4' : proj X r₃ = w := h4
  by_cases hi : i ∈ Y
  · have hj : j ∉ Y := fun hj => hY ⟨hi, hj⟩
    have m := exchs_congr (r₁ ++ s₀ ++ [i]) r₃
      (move_left (X := X) (Y := Y) (a := j) (p := s) fun b hb =>
        ⟨fun h => hs' b hb h.1, fun h => hj h.2⟩)
    refine ⟨r₁ ++ s₀, s ++ r₃, by simpa using m, ?_, ?_⟩
    · rw [proj_append, hs₀', List.append_nil, h1']
    · rw [proj_append, hsX, List.nil_append, h4']
  · have m := exchs_congr (r₁ ++ s₀) (j :: r₃)
      (exchs_symm (move_left (X := X) (Y := Y) (a := i) (p := s) fun b hb =>
        ⟨fun h => hs' b hb h.1, fun h => hi h.2⟩))
    refine ⟨r₁ ++ s₀ ++ s, r₃, by simpa using m, ?_, h4'⟩
    rw [proj_append, proj_append, hs₀', hsX, List.append_nil, List.append_nil, h1']

end Exchanges

/-! ## Exchanges are flips; flips of a part lift -/

section Lift

variable {S : VSys Θ} {X Y : Finset Θ}

theorem cut_eq (cut : (X ∩ Y).card ≤ 1) {i j : Θ} (hiX : i ∈ X) (hiY : i ∈ Y) (hjX : j ∈ X)
    (hjY : j ∈ Y) : i = j :=
  Finset.card_le_one.mp cut i (Finset.mem_inter.mpr ⟨hiX, hiY⟩) j (Finset.mem_inter.mpr ⟨hjX, hjY⟩)

omit [DecidableEq Θ] in
theorem ne_of_indep (cover : ∀ i, i ∈ X ∨ i ∈ Y) {i j : Θ} (h : Indep X Y i j) : i ≠ j := by
  rintro rfl
  rcases cover i with hi | hi
  · exact h.1 ⟨hi, hi⟩
  · exact h.2 ⟨hi, hi⟩

/-- An exchange in a run is a flip. -/
theorem exch_flip (cover : ∀ i, i ∈ X ∨ i ∈ Y) (h : Splits S X Y) {a b : List Θ}
    (ha : IsRun S a) (he : Exch X Y a b) : Flip S a b := by
  have hb : IsRun S b := by
    obtain ⟨ex, ey⟩ := exch_proj he
    have hx := isRun_of_restrict (isRun_proj (splits_left h) ha)
    have hy := isRun_of_restrict (isRun_proj (splits_right h) ha)
    rw [ex] at hx
    rw [ey] at hy
    exact isRun_of_proj h hx hy
  cases he with
  | mk u w i j hij => exact Flip.mk u w i j (ne_of_indep cover hij) ha hb

theorem exchs_flips (cover : ∀ i, i ∈ X ∨ i ∈ Y) (h : Splits S X Y) {a b : List Θ}
    (ha : IsRun S a) (he : Exchs X Y a b) : Flips S a b := by
  induction he with
  | refl => exact ReflTransGen.refl
  | tail _ he' ih => exact ih.tail (exch_flip cover h (flips_isRun ha ih) he')

/-- Flips of the subword on `X` lift to flips of the run keeping the subword on `Y`. -/
theorem lift_flips (cover : ∀ i, i ∈ X ∨ i ∈ Y) (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y)
    {r : List Θ} (hr : IsRun S r) {a : List Θ} (hf : Flips (S.restrict X) (proj X r) a) :
    ∃ r', Flips S r r' ∧ proj X r' = a ∧ proj Y r' = proj Y r := by
  induction hf with
  | refl => exact ⟨r, ReflTransGen.refl, rfl, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨r₁, hf₁, hx₁, hy₁⟩ := ih
    have hr₁ := flips_isRun hr hf₁
    cases hbc with
    | mk u w i j hij h₁ h₂ =>
      have hiX : i ∈ X := by
        have : i ∈ proj X r₁ := by rw [hx₁]; simp
        exact (mem_proj.mp this).2
      have hjX : j ∈ X := by
        have : j ∈ proj X r₁ := by rw [hx₁]; simp
        exact (mem_proj.mp this).2
      have hY : ¬ (i ∈ Y ∧ j ∈ Y) := fun hij' => hij (cut_eq cut hiX hij'.1 hjX hij'.2)
      obtain ⟨p, q, he, hp, hq⟩ := exchs_adjacent (Y := Y) hx₁ hY
      have hf₂ := exchs_flips cover h hr₁ he
      have hpr := flips_isRun hr₁ hf₂
      have hyp : proj Y (p ++ i :: j :: q) = proj Y r := (exchs_proj he).2.symm.trans hy₁
      have hx' : proj X (p ++ j :: i :: q) = u ++ j :: i :: w := by
        rw [proj_append, proj_cons_of_mem _ hjX, proj_cons_of_mem _ hiX, hp, hq]
      have hy' : proj Y (p ++ j :: i :: q) = proj Y r := (proj_swap hY p q).symm.trans hyp
      have hrun : IsRun S (p ++ j :: i :: q) :=
        isRun_of_proj h (by rw [hx']; exact isRun_of_restrict h₂)
          (by rw [hy']; exact isRun_of_restrict (isRun_proj (splits_right h) hr))
      exact ⟨p ++ j :: i :: q, (hf₁.trans hf₂).tail (Flip.mk p q i j hij hpr hrun), hx', hy'⟩

/-- Runs whose subwords are in the same classes of the parts are in the same class. -/
theorem flips_of_proj (cover : ∀ i, i ∈ X ∨ i ∈ Y) (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y)
    {r r' : List Θ} (hr : IsRun S r) (hX : Flips (S.restrict X) (proj X r) (proj X r'))
    (hY : Flips (S.restrict Y) (proj Y r) (proj Y r')) : Flips S r r' := by
  obtain ⟨r₁, f₁, x₁, y₁⟩ := lift_flips cover cut h hr hX
  have hr₁ := flips_isRun hr f₁
  obtain ⟨r₂, f₂, y₂, x₂⟩ := lift_flips (X := Y) (Y := X) (a := proj Y r') (fun i => (cover i).symm)
    (by rwa [Finset.inter_comm]) (splits_symm h) hr₁ (by rw [y₁]; exact hY)
  exact f₁.trans (f₂.trans (exchs_flips cover h (flips_isRun hr₁ f₂)
    (exchs_of_proj cover r' r₂ (x₂.trans x₁) y₂)))

end Lift

/-! ## Merging -/

section Merge

variable {X Y : Finset Θ}

theorem merge_nil {b : List Θ} (hb : ∀ y ∈ b, y ∈ Y)
    (hc : ∀ c, c ∈ X → c ∈ Y → ([] : List Θ).count c = b.count c) :
    ∃ w, proj X w = [] ∧ proj Y w = b := by
  refine ⟨b, proj_eq_nil_iff.mpr fun y hy hyX => ?_, proj_eq_self hb⟩
  have h0 : b.count y = 0 := by rw [← hc y hyX (hb y hy)]; simp
  exact (List.count_pos_iff.mpr hy).ne' h0

/-- A word on `X` and a word on `Y` with the same common steps are the subwords of one word. -/
theorem exists_merge (cut : (X ∩ Y).card ≤ 1) (n : ℕ) :
    ∀ a b : List Θ, a.length + b.length ≤ n → (∀ x ∈ a, x ∈ X) → (∀ y ∈ b, y ∈ Y) →
      (∀ c, c ∈ X → c ∈ Y → a.count c = b.count c) → ∃ w, proj X w = a ∧ proj Y w = b := by
  induction n with
  | zero =>
    intro a b hn _ hb hc
    have ha : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha
    exact merge_nil hb hc
  | succ n ih =>
    intro a b hn ha hb hc
    cases a with
    | nil => exact merge_nil hb hc
    | cons x a' =>
      have hxX : x ∈ X := ha x (List.mem_cons_self ..)
      have ha' : ∀ z ∈ a', z ∈ X := fun z hz => ha z (List.mem_cons_of_mem _ hz)
      simp only [List.length_cons] at hn
      by_cases hxY : x ∈ Y
      · cases b with
        | nil =>
          have := hc x hxX hxY
          simp at this
        | cons y b' =>
          have hyY : y ∈ Y := hb y (List.mem_cons_self ..)
          have hb' : ∀ z ∈ b', z ∈ Y := fun z hz => hb z (List.mem_cons_of_mem _ hz)
          simp only [List.length_cons] at hn
          by_cases hyX : y ∈ X
          · have hyx : y = x := cut_eq cut hyX hyY hxX hxY
            subst hyx
            obtain ⟨w, h1, h2⟩ := ih a' b' (by omega) ha' hb' fun c hcX hcY => by
              simpa [List.count_cons] using hc c hcX hcY
            exact ⟨y :: w, by rw [proj_cons_of_mem _ hyX, h1], by rw [proj_cons_of_mem _ hyY, h2]⟩
          · obtain ⟨w, h1, h2⟩ := ih (x :: a') b' (by simp only [List.length_cons]; omega) ha hb'
              fun c hcX hcY => by
                have hyc : y ≠ c := fun e => hyX (e ▸ hcX)
                simpa [List.count_cons, hyc] using hc c hcX hcY
            exact ⟨y :: w, by rw [proj_cons_of_not_mem _ hyX, h1],
              by rw [proj_cons_of_mem _ hyY, h2]⟩
      · obtain ⟨w, h1, h2⟩ := ih a' b (by omega) ha' hb fun c hcX hcY => by
          have hxc : x ≠ c := fun e => hxY (e ▸ hcY)
          simpa [List.count_cons, hxc] using hc c hcX hcY
        exact ⟨x :: w, by rw [proj_cons_of_mem _ hxX, h1], by rw [proj_cons_of_not_mem _ hxY, h2]⟩

variable {S : VSys Θ}

/-- Runs of the two parts to the parts of `t` merge to a run of `S` to `t`. -/
theorem merge_run (cover : ∀ i, i ∈ X ∨ i ∈ Y) (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y)
    {t : Θ → ℕ} (a : RunsTo (S.restrict X) (mask X t)) (b : RunsTo (S.restrict Y) (mask Y t)) :
    ∃ r, IsRun S r ∧ vec r = t ∧ proj X r = a.1 ∧ proj Y r = b.1 := by
  have haX : ∀ x ∈ a.1, x ∈ X := fun x hx => by
    by_contra hxX
    have h0 : vec a.1 x = 0 := by rw [a.2.2]; simp [mask, hxX]
    exact (List.count_pos_iff.mpr hx).ne' h0
  have hbY : ∀ y ∈ b.1, y ∈ Y := fun y hy => by
    by_contra hyY
    have h0 : vec b.1 y = 0 := by rw [b.2.2]; simp [mask, hyY]
    exact (List.count_pos_iff.mpr hy).ne' h0
  have hc : ∀ c, c ∈ X → c ∈ Y → a.1.count c = b.1.count c := fun c hcX hcY => by
    have e1 := congrFun a.2.2 c
    have e2 := congrFun b.2.2 c
    simp only [vec, mask, hcX, hcY, if_true] at e1 e2
    rw [e1, e2]
  obtain ⟨r, hx, hy⟩ := exists_merge cut _ a.1 b.1 le_rfl haX hbY hc
  refine ⟨r, isRun_of_proj h (by rw [hx]; exact isRun_of_restrict a.2.1)
    (by rw [hy]; exact isRun_of_restrict b.2.1), ?_, hx, hy⟩
  funext i
  rcases cover i with hi | hi
  · have e := congrFun (vec_proj X r) i
    rw [hx, a.2.2] at e
    simpa [mask, hi] using e.symm
  · have e := congrFun (vec_proj Y r) i
    rw [hy, b.2.2] at e
    simpa [mask, hi] using e.symm

end Merge

/-! ## Classes -/

section Classes

variable {S : VSys Θ} {X Y : Finset Θ}

/-- The subword of a run to `t` on a part, as a run of the part to the part of `t`. -/
def projRun (hm : ∀ x, S.legal x → S.legal (mask X x)) {t : Θ → ℕ} (r : RunsTo S t) :
    RunsTo (S.restrict X) (mask X t) :=
  ⟨proj X r.1, isRun_proj hm r.2.1, by rw [vec_proj, r.2.2]⟩

/-- The pair of part classes of a class. -/
def classPair (h : Splits S X Y) (t : Θ → ℕ) :
    Class S t → Class (S.restrict X) (mask X t) × Class (S.restrict Y) (mask Y t) :=
  Quot.lift (fun r => (Quot.mk _ (projRun (splits_left h) r), Quot.mk _ (projRun (splits_right h) r)))
    fun _ _ hab => Prod.ext (mk_eq_iff.mpr (flips_proj (splits_left h) hab))
      (mk_eq_iff.mpr (flips_proj (splits_right h) hab))

theorem classPair_bijective (cover : ∀ i, i ∈ X ∨ i ∈ Y) (cut : (X ∩ Y).card ≤ 1)
    (h : Splits S X Y) (t : Θ → ℕ) : Function.Bijective (classPair h t) := by
  constructor
  · intro c d hcd
    induction c using Quot.ind with
    | mk a =>
      induction d using Quot.ind with
      | mk b =>
        have e1 : (Quot.mk _ (projRun (splits_left h) a) : Class (S.restrict X) (mask X t)) =
            Quot.mk _ (projRun (splits_left h) b) := congrArg Prod.fst hcd
        have e2 : (Quot.mk _ (projRun (splits_right h) a) : Class (S.restrict Y) (mask Y t)) =
            Quot.mk _ (projRun (splits_right h) b) := congrArg Prod.snd hcd
        exact mk_eq_iff.mpr (flips_of_proj cover cut h a.2.1 (mk_eq_iff.mp e1) (mk_eq_iff.mp e2))
  · rintro ⟨c, d⟩
    induction c using Quot.ind with
    | mk a =>
      induction d using Quot.ind with
      | mk b =>
        obtain ⟨r, hr, hrt, hx, hy⟩ := merge_run cover cut h a b
        refine ⟨Quot.mk _ ⟨r, hr, hrt⟩, Prod.ext ?_ ?_⟩
        · exact congrArg (Quot.mk _) (Subtype.ext hx)
        · exact congrArg (Quot.mk _) (Subtype.ext hy)

end Classes

/-! ## The two statements -/

/-- Classes factor over two parts with at most one common thread. -/
theorem classes_split (S : VSys Θ) (X Y : Finset Θ) (cover : ∀ i, i ∈ X ∨ i ∈ Y)
    (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y) (t : Θ → ℕ) :
    classes S t = classes (S.restrict X) (mask X t) * classes (S.restrict Y) (mask Y t) := by
  rw [classes, classes, classes, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective _ (classPair_bijective cover cut h t))

/-- So does reachability. -/
theorem reached_split (S : VSys Θ) (X Y : Finset Θ) (cover : ∀ i, i ∈ X ∨ i ∈ Y)
    (cut : (X ∩ Y).card ≤ 1) (h : Splits S X Y) (t : Θ → ℕ) :
    Reached S t ↔ Reached (S.restrict X) (mask X t) ∧ Reached (S.restrict Y) (mask Y t) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨proj X r, isRun_proj (splits_left h) hr, vec_proj X r⟩,
      ⟨proj Y r, isRun_proj (splits_right h) hr, vec_proj Y r⟩⟩
  · rintro ⟨⟨a, ha, hat⟩, ⟨b, hb, hbt⟩⟩
    obtain ⟨r, hr, hrt, -, -⟩ := merge_run cover cut h ⟨a, ha, hat⟩ ⟨b, hb, hbt⟩
    exact ⟨r, hr, hrt⟩

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.proj_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_append

/-- info: 'Minerva.Process.Cubes.proj_cons_of_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_cons_of_mem

/-- info: 'Minerva.Process.Cubes.proj_cons_of_not_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_cons_of_not_mem

/-- info: 'Minerva.Process.Cubes.mem_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.mem_proj

/-- info: 'Minerva.Process.Cubes.proj_eq_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_eq_nil_iff

/-- info: 'Minerva.Process.Cubes.proj_eq_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_eq_self

/-- info: 'Minerva.Process.Cubes.proj_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.proj_swap

/-- info: 'Minerva.Process.Cubes.vec_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_proj

/-- info: 'Minerva.Process.Cubes.exists_prefix_of_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_prefix_of_proj

/-- info: 'Minerva.Process.Cubes.splits_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.splits_left

/-- info: 'Minerva.Process.Cubes.splits_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.splits_right

/-- info: 'Minerva.Process.Cubes.splits_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.splits_symm

/-- info: 'Minerva.Process.Cubes.isRun_of_restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_of_restrict

/-- info: 'Minerva.Process.Cubes.isRun_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_proj

/-- info: 'Minerva.Process.Cubes.isRun_of_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_of_proj

/-- info: 'Minerva.Process.Cubes.flips_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_proj

/-- info: 'Minerva.Process.Cubes.indep_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.indep_symm

/-- info: 'Minerva.Process.Cubes.indep_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.indep_comm

/-- info: 'Minerva.Process.Cubes.exch_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exch_symm

/-- info: 'Minerva.Process.Cubes.exchs_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_symm

/-- info: 'Minerva.Process.Cubes.exch_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exch_congr

/-- info: 'Minerva.Process.Cubes.exchs_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_congr

/-- info: 'Minerva.Process.Cubes.exch_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exch_proj

/-- info: 'Minerva.Process.Cubes.exchs_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_proj

/-- info: 'Minerva.Process.Cubes.move_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.move_left

/-- info: 'Minerva.Process.Cubes.split_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.split_first

/-- info: 'Minerva.Process.Cubes.exchs_of_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_of_proj

/-- info: 'Minerva.Process.Cubes.exchs_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_adjacent

/-- info: 'Minerva.Process.Cubes.cut_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cut_eq

/-- info: 'Minerva.Process.Cubes.ne_of_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.ne_of_indep

/-- info: 'Minerva.Process.Cubes.exch_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exch_flip

/-- info: 'Minerva.Process.Cubes.exchs_flips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exchs_flips

/-- info: 'Minerva.Process.Cubes.lift_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.lift_flips

/-- info: 'Minerva.Process.Cubes.flips_of_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_of_proj

/-- info: 'Minerva.Process.Cubes.merge_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.merge_nil

/-- info: 'Minerva.Process.Cubes.exists_merge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_merge

/-- info: 'Minerva.Process.Cubes.merge_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.merge_run

/-- info: 'Minerva.Process.Cubes.classPair_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classPair_bijective

/-- info: 'Minerva.Process.Cubes.classes_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classes_split

/-- info: 'Minerva.Process.Cubes.reached_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.reached_split
