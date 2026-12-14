import Minerva.Process.Cubes.Forward

/-! # Vector systems: the forward cube axiom gives the local count and the count

Under Droste's forward cube axiom (`ForwardCube`): `I2Local_of_forward`, the ending cubes of every
class, counted with their fibers, have Euler characteristic one (`I2Local`, register Q513 (a));
`I2_of_forward`, the classes of runs to a target are counted by the alternating sum over the
legal cubes below it (`I2`); `hasMeets_of_forward`, two prefixes of a class have a greatest
common prefix class (`HasMeets`). Meets exist for any two runs (`meets_aux`).

With right cancellation the fiber of a legal cube is 1 or 0 as the class ends with it or not
(`fiber_cone`), so `I2Local` says that the ending cubes of a class, the empty cube included,
have alternating sum 0 (`endSum`). Induction on the length, with the origin moved to a first step `a`
of the class, `r ~ a :: u`, and `C'` the class of `u` seen from `e a`:

* if `a` occurs twice in `r`, the ending cubes of `r` are those of `C'`;
* if `a` occurs once, the ending cubes without `a` are those of `C'`, and the ending cubes with
  `a` are `insert a B` for the ending cubes `B` of the class `D` with `D · a` the class of `r`
  (none if the class does not end with `a`).

So `endSum r = endSum' u - endSum d` with `|u| = |d|`, and both vanish unless `r = [a]`.

The count from the forward axiom alone was not found in print (scoped search). Its antimatroid
case is in print: Edelman and Jamison, Geometriae Dedicata 19 (1985), Thm. 4.3. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-! ## Vectors below a target -/

theorem down_add {x y : Θ → ℕ} {B : Finset Θ} (h : ∀ i ∈ B, 0 < y i) :
    down (x + y) B = x + down y B := by
  funext i
  simp only [down, Pi.add_apply]
  split_ifs with hi
  · have := h i hi
    omega
  · rfl

theorem down_down {t : Θ → ℕ} {a : Θ} {B : Finset Θ} (ha : a ∉ B) :
    down (down t {a}) B = down t (insert a B) := by
  funext i
  simp only [down, Finset.mem_insert, Finset.mem_singleton]
  by_cases hia : i = a
  · subst hia
    simp [ha]
  · simp [hia]

theorem eq_singleton_of_toFinset {v : List Θ} {a : Θ} (hv : v.Nodup) (h : v.toFinset = {a}) :
    v = [a] :=
  List.perm_singleton.mp
    (List.perm_of_nodup_nodup_toFinset_eq hv (List.nodup_singleton a) (by simpa using h))

/-! ## Ending cubes -/

theorem endsWith_pos {r : List Θ} {A : Finset Θ} (h : EndsWith S r A) {i : Θ} (hi : i ∈ A) :
    0 < r.count i :=
  h.1.1 i hi

theorem endsWith_flips {r r' : List Θ} {A : Finset Θ} (h : Flips S r r') (hA : EndsWith S r A) :
    EndsWith S r' A := by
  obtain ⟨hc, u, v, hv, hvA, hf⟩ := hA
  exact ⟨flips_vec h ▸ hc, u, v, hv, hvA, (flips_symm h).trans hf⟩

theorem endsWith_nil_iff (h : IsRun S []) {A : Finset Θ} : EndsWith S [] A ↔ A = ∅ := by
  constructor
  · intro hA
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have := endsWith_pos hA hi
    simp at this
  · rintro rfl
    exact endsWith_empty h

/-- A run ends with its last step. -/
theorem endsWith_last {d : List Θ} {a : Θ} (h : IsRun S (d ++ [a])) :
    EndsWith S (d ++ [a]) {a} := by
  refine ⟨⟨fun i hi => ?_, fun B hB => ?_⟩, d, [a], List.nodup_singleton a, by simp,
    ReflTransGen.refl⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    exact List.count_pos_iff.mpr (by simp)
  · rcases Finset.subset_singleton_iff.mp hB with rfl | rfl
    · rw [down_empty]
      exact isRun_legal h
    · rw [← vec_eq_down rfl (List.nodup_singleton a) (by simp)]
      exact isRun_legal (isRun_of_prefix h (List.prefix_append _ _))

theorem exists_last_of_endsWith {r : List Θ} {a : Θ} (h : EndsWith S r {a}) :
    ∃ d, Flips S r (d ++ [a]) := by
  obtain ⟨-, p, v, hv, hvA, hf⟩ := h
  exact ⟨p, by rwa [eq_singleton_of_toFinset hv hvA] at hf⟩

/-! ## Ending cubes seen from a first step -/

/-- An ending cube of `u` seen from `e a` ends `a :: u`. -/
theorem endsWith_cons_of_shift {a : Θ} {u : List Θ} {A : Finset Θ} (hr : IsRun S (a :: u))
    (h : EndsWith (S.shift (vec [a])) u A) : EndsWith S (a :: u) A := by
  obtain ⟨⟨hpos, hleg⟩, p, v, hv, hvA, hf⟩ := h
  have h0 : IsRun S [a] := isRun_of_prefix hr (by simp)
  refine ⟨⟨fun i hi => ?_, fun B hB => ?_⟩, a :: p, v, hv, hvA, ?_⟩
  · have := hpos i hi
    rw [vec_cons, Pi.add_apply]
    omega
  · rw [vec_cons, down_add fun i hi => hpos i (hB hi)]
    exact hleg B hB
  · simpa using flips_append_left h0 hf

/-- An ending cube of `a :: u` that avoids `a`, or any ending cube if `a` occurs twice, ends `u`
seen from `e a`. -/
theorem endsWith_shift_of_cons (h : ForwardCube S) {a : Θ} {u : List Θ} {A : Finset Θ}
    (hr : IsRun S (a :: u)) (hA : EndsWith S (a :: u) A) (hc : a ∉ A ∨ 2 ≤ (a :: u).count a) :
    EndsWith (S.shift (vec [a])) u A := by
  obtain ⟨⟨hpos, hleg⟩, p, v, hv, hvA, hf⟩ := hA
  obtain ⟨w, ⟨p1, t1, he, hap, rfl, -⟩, hfl⟩ := resid_flips h hr hf
  have hcount : (a :: u).count a = (p ++ v).count a := congrFun (flips_vec hf) a
  have bad : a ∈ v → a ∉ p → False := by
    intro hav hap'
    have hA' : a ∈ A := by rw [← hvA]; exact List.mem_toFinset.mpr hav
    have h1 : (p ++ v).count a = 1 := by
      rw [List.count_append, List.count_eq_zero_of_not_mem hap', List.count_eq_one_of_mem hv hav]
    rcases hc with hc | hc
    · exact hc hA'
    · omega
  obtain ⟨p2, rfl, rfl⟩ : ∃ p2, p = p1 ++ a :: p2 ∧ t1 = p2 ++ v := by
    rcases List.append_eq_append_iff.mp he with ⟨e, rfl, he2⟩ | ⟨e, rfl, he2⟩
    · exact (bad (by rw [he2]; simp) (fun hm => hap (List.mem_append_left _ hm))).elim
    · rcases List.cons_eq_append_iff.mp he2 with ⟨rfl, he3⟩ | ⟨e', rfl, rfl⟩
      · exact (bad (by rw [he3]; simp) (by simpa using hap)).elim
      · exact ⟨e', rfl, rfl⟩
  have hposu : ∀ i ∈ A, 0 < vec u i := by
    intro i hi
    have hiv : i ∈ v := by rw [← hvA] at hi; exact List.mem_toFinset.mp hi
    have := congrFun (flips_vec hfl) i
    simp only [vec] at this ⊢
    rw [this, List.count_append, List.count_append, List.count_eq_one_of_mem hv hiv]
    omega
  refine ⟨⟨hposu, fun B hB => ?_⟩, p1 ++ p2, v, hv, hvA, by simpa using hfl⟩
  show S.legal (vec [a] + down (vec u) B)
  rw [← down_add fun i hi => hposu i (hB hi), ← vec_cons]
  exact hleg B hB

/-- If `a` occurs once in `a :: u` and the class ends with `a`, as `d ++ [a]`, the ending cubes
containing `a` are `insert a B` for the ending cubes `B` of `d`. -/
theorem endsWith_insert_iff (h : ForwardCube S) {a : Θ} {u d : List Θ} {B : Finset Θ}
    (hu : IsRun S (a :: u)) (hf : Flips S (a :: u) (d ++ [a])) (hcnt : (a :: u).count a = 1)
    (haB : a ∉ B) : EndsWith S (a :: u) (insert a B) ↔ EndsWith S d B := by
  have hd : IsRun S (d ++ [a]) := flips_isRun hu hf
  have hd0 : IsRun S d := isRun_of_prefix hd (List.prefix_append _ _)
  have hvt : vec (d ++ [a]) = vec (a :: u) := (flips_vec hf).symm
  have hvd : vec d = down (vec (a :: u)) {a} := vec_eq_down hvt (List.nodup_singleton a) (by simp)
  have hnd : ∀ l : List Θ, l.Nodup → a ∉ l → (l ++ [a]).Nodup := fun l hl ha =>
    hl.append (List.nodup_singleton a) (List.disjoint_singleton.mpr ha)
  constructor
  · rintro ⟨hc, p, v, hv, hvA, hfl⟩
    have hp : IsRun S p := isRun_of_prefix (flips_isRun hu hfl) (List.prefix_append _ _)
    have hpv : vec p = down (vec (a :: u)) (insert a B) := vec_eq_down (flips_vec hfl).symm hv hvA
    have hB2 : (B.toList ++ [a]).Nodup := hnd _ (Finset.nodup_toList B) (by simpa using haB)
    have hf2 := cube_flips hc hp hpv hv hB2 hvA (by ext x; simp)
    have hchain : Flips S ((p ++ B.toList) ++ [a]) (d ++ [a]) := by
      simpa using (flips_symm hf2).trans ((flips_symm hfl).trans hf)
    have hrun : IsRun S ((p ++ B.toList) ++ [a]) := by
      simpa using flips_isRun (flips_isRun hu hfl) hf2
    have hrc := rightCancel_of_forward S h _ _ a hrun hd hchain
    refine ⟨⟨fun i hi => ?_, fun B' hB' => ?_⟩, p, B.toList, Finset.nodup_toList B,
      Finset.toList_toFinset B, flips_symm hrc⟩
    · have hia : i ≠ a := fun e => haB (e ▸ hi)
      rw [hvd]
      simp only [down, Finset.mem_singleton, hia, if_false]
      exact hc.1 i (Finset.mem_insert_of_mem hi)
    · rw [hvd, down_down (fun hm => haB (hB' hm))]
      exact hc.2 _ (Finset.insert_subset_insert a hB')
  · rintro ⟨hcB, p, v, hv, hvB, hfl⟩
    have hp : IsRun S p := isRun_of_prefix (flips_isRun hd0 hfl) (List.prefix_append _ _)
    have hpv : vec p = down (vec d) B := vec_eq_down (flips_vec hfl).symm hv hvB
    have hav : a ∉ v := fun hm => haB (by rw [← hvB]; exact List.mem_toFinset.mpr hm)
    have hge : ∀ i, vec d i ≤ vec (a :: u) i := fun i => by
      rw [← hvt, vec_append, Pi.add_apply]
      omega
    refine ⟨⟨fun i hi => ?_, fun B' hB' => ?_⟩, p, v ++ [a], hnd v hv hav, by simp [hvB],
      by simpa using hf.trans (flips_append_right hfl hd)⟩
    · rcases Finset.mem_insert.mp hi with hia | hi
      · rw [hia]
        show 0 < (a :: u).count a
        omega
      · exact Nat.lt_of_lt_of_le (hcB.1 i hi) (hge i)
    · by_cases haB' : a ∈ B'
      · have hsub : B'.erase a ⊆ B := Finset.subset_insert_iff.mp hB'
        rw [← Finset.insert_erase haB', ← down_down (Finset.notMem_erase a B'), ← hvd]
        exact hcB.2 _ hsub
      · have hsub : B' ⊆ B := (Finset.subset_insert_iff_of_notMem haB').mp hB'
        -- the ladder: put `B'` last among the steps of `B`, then `a`
        set w2 := (B \ B').toList ++ B'.toList with hw2
        have hw2n : w2.Nodup := (Finset.nodup_toList _).append (Finset.nodup_toList _)
          (by
            intro x hx1 hx2
            simp only [Finset.mem_toList, Finset.mem_sdiff] at hx1 hx2
            exact hx1.2 hx2)
        have hw2B : w2.toFinset = B := by
          ext x
          simp only [hw2, List.toFinset_append, Finset.toList_toFinset, Finset.mem_union,
            Finset.mem_sdiff]
          constructor
          · rintro (⟨hx, -⟩ | hx)
            · exact hx
            · exact hsub hx
          · intro hx
            by_cases hx' : x ∈ B'
            · exact Or.inr hx'
            · exact Or.inl ⟨hx, hx'⟩
        have hdw : Flips S d (p ++ w2) := hfl.trans (cube_flips hcB hp hpv hv hw2n hvB hw2B)
        have hchain : Flips S (a :: u) ((p ++ w2) ++ [a]) := hf.trans (flips_append_right hdw hd)
        have hcw : ((p ++ w2) ++ [a]).count a = 1 := by
          rw [← hcnt]
          exact (congrFun (flips_vec hchain) a).symm
        have haw : a ∉ p ++ w2 := by
          intro hm
          have h2 : (p ++ w2).count a + [a].count a = 1 := by rw [← List.count_append]; exact hcw
          have := List.count_pos_iff.mpr hm
          simp only [List.count_singleton_self] at h2
          omega
        obtain ⟨v0, ⟨p0, t0, he, hap0, rfl, hrun0⟩, -⟩ := resid_flips h hu hchain
        obtain ⟨rfl, rfl⟩ : p0 = p ++ w2 ∧ t0 = [] := by
          rcases List.append_eq_append_iff.mp he with ⟨e, rfl, he2⟩ | ⟨e, he1, he2⟩
          · have : e = [] ∧ t0 = [] := by
              cases e with
              | nil => simpa using he2
              | cons x e => simp at he2
            obtain ⟨rfl, rfl⟩ := this
            exact ⟨by simp, rfl⟩
          · rcases List.cons_eq_append_iff.mp he2 with ⟨rfl, he3⟩ | ⟨e', rfl, he3⟩
            · simp only [List.append_nil] at he1
              simp only [List.cons.injEq, true_and] at he3
              exact ⟨he1.symm, he3.symm⟩
            · exact absurd (by rw [he1]; simp) haw
        have hlast : vec (a :: (p ++ (B \ B').toList) ++ B'.toList) = vec (a :: u) := by
          rw [flips_vec hchain, show a :: (p ++ (B \ B').toList) ++ B'.toList = a :: (p ++ w2) by
            simp [hw2]]
          exact vec_perm (List.perm_append_singleton a _).symm
        rw [← vec_eq_down hlast (Finset.nodup_toList B') (Finset.toList_toFinset B')]
        exact isRun_legal (isRun_of_prefix hrun0 (by simp [hw2]))

/-! ## The alternating sum of the ending cubes -/

open Classical in
/-- The ending cubes of the class of `r`, the empty cube included, counted with sign. -/
noncomputable def endSum [Fintype Θ] (S : VSys Θ) (r : List Θ) : ℤ :=
  ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (EndsWith S r), (-1 : ℤ) ^ A.card

theorem endSum_congr [Fintype Θ] {S' : VSys Θ} {r r' : List Θ}
    (h : ∀ A, EndsWith S r A ↔ EndsWith S' r' A) : endSum S r = endSum S' r' := by
  unfold endSum
  congr 1
  ext A
  simp [h]

open Classical in
/-- The alternating sum of the ending cubes is 1 at the empty run and 0 elsewhere. -/
theorem endSum_eq [Fintype Θ] : ∀ (n : ℕ) (S : VSys Θ), ForwardCube S → ∀ r : List Θ,
    r.length = n → IsRun S r → endSum S r = if r = [] then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro S _ r hn hr
    obtain rfl := List.length_eq_zero_iff.mp hn
    rw [if_pos rfl]
    have e : (Finset.univ : Finset (Finset Θ)).filter (EndsWith S []) = {∅} := by
      ext A
      simp [endsWith_nil_iff hr]
    unfold endSum
    rw [e, Finset.sum_singleton]
    simp
  | succ n ih =>
    intro S h r hn hr
    obtain ⟨a, u, rfl⟩ : ∃ a u, r = a :: u := by
      cases r with
      | nil => simp at hn
      | cons a u => exact ⟨a, u, rfl⟩
    rw [if_neg (List.cons_ne_nil a u)]
    have hun : u.length = n := by simpa using hn
    have ha : IsRun S [a] := isRun_of_prefix hr (by simp)
    have ih' := ih _ (forwardCube_shift h ha) u hun (isRun_shift_of_cons hr)
    by_cases h2 : 2 ≤ (a :: u).count a
    · have e : endSum S (a :: u) = endSum (S.shift (vec [a])) u := endSum_congr fun A =>
        ⟨fun hA => endsWith_shift_of_cons h hr hA (Or.inr h2), endsWith_cons_of_shift hr⟩
      rw [e, ih', if_neg]
      rintro rfl
      simp at h2
    · have h1 : (a :: u).count a = 1 := by
        have := List.count_pos_iff.mpr (List.mem_cons_self (a := a) (l := u))
        omega
      have hu0 : u.count a = 0 := by simpa using h1
      have hnot : ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S (a :: u))).filter
          (fun A => a ∉ A) = (Finset.univ : Finset (Finset Θ)).filter
            (EndsWith (S.shift (vec [a])) u) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hA, haA⟩
          exact endsWith_shift_of_cons h hr hA (Or.inl haA)
        · intro hA
          refine ⟨endsWith_cons_of_shift hr hA, fun haA => ?_⟩
          have := endsWith_pos hA haA
          omega
      have hsplit : endSum S (a :: u) =
          (∑ A ∈ ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S (a :: u))).filter
            (fun A => a ∈ A), (-1 : ℤ) ^ A.card) + endSum (S.shift (vec [a])) u := by
        unfold endSum
        rw [← hnot, Finset.sum_filter_add_sum_filter_not]
      rw [hsplit, ih']
      by_cases hE : EndsWith S (a :: u) {a}
      · obtain ⟨d, hd⟩ := exists_last_of_endsWith hE
        have hdrun : IsRun S (d ++ [a]) := flips_isRun hr hd
        have hdn : d.length = n := by
          have := (perm_of_vec (flips_vec hd)).length_eq
          simp at this
          omega
        have hd0 : d.count a = 0 := by
          have := congrFun (flips_vec hd) a
          simp only [vec, List.count_append] at this
          simp at this
          omega
        have himg : ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S (a :: u))).filter
            (fun A => a ∈ A) =
            ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S d)).image (insert a) := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨hA, haA⟩
            refine ⟨A.erase a, ?_, Finset.insert_erase haA⟩
            rw [← endsWith_insert_iff h hr hd h1 (Finset.notMem_erase a A),
              Finset.insert_erase haA]
            exact hA
          · rintro ⟨B, hB, rfl⟩
            have haB : a ∉ B := fun hm => by
              have := endsWith_pos hB hm
              omega
            exact ⟨(endsWith_insert_iff h hr hd h1 haB).mpr hB, Finset.mem_insert_self a B⟩
        have hnotin :
            ∀ B ∈ (Finset.univ : Finset (Finset Θ)).filter (EndsWith S d), a ∉ B := by
          intro B hB hm
          have := endsWith_pos (Finset.mem_filter.mp hB).2 hm
          omega
        have hin :
            (∑ A ∈ ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S (a :: u))).filter
              (fun A => a ∈ A), (-1 : ℤ) ^ A.card) = - endSum S d := by
          rw [himg, Finset.sum_image]
          · unfold endSum
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun B hB => ?_
            rw [Finset.card_insert_of_notMem (hnotin B hB), pow_succ]
            ring
          · intro B₁ h₁ B₂ h₂ e
            have := congrArg (fun X => Finset.erase X a) e
            simpa [Finset.erase_insert (hnotin B₁ h₁), Finset.erase_insert (hnotin B₂ h₂)]
              using this
        rw [hin, ih S h d hdn (isRun_of_prefix hdrun (List.prefix_append _ _))]
        by_cases hu : u = []
        · subst hu
          have : d = [] := List.length_eq_zero_iff.mp (by simp at hun; omega)
          simp [this]
        · have : d ≠ [] := fun hd' =>
            hu (List.length_eq_zero_iff.mp (by simp [hd'] at hdn; omega))
          simp [hu, this]
      · have hempty : ((Finset.univ : Finset (Finset Θ)).filter (EndsWith S (a :: u))).filter
            (fun A => a ∈ A) = ∅ := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hA haA
          exact hE (endsWith_mono hr hA (Finset.singleton_subset_iff.mpr haA))
        have hu : u ≠ [] := by
          rintro rfl
          exact hE (endsWith_last (d := []) hr)
        rw [hempty, Finset.sum_empty, if_neg hu, add_zero]

/-! ## The local count and the count -/

variable (S) in
open Classical in
/-- The forward cube axiom gives the local count. -/
theorem I2Local_of_forward [Fintype Θ] (h : ForwardCube S) : I2Local S := by
  intro r hr hne
  have cancel := rightCancel_of_forward S h
  set K := (Finset.univ : Finset (Finset Θ)).filter (EndsWith S r) with hK
  have h0 : ∅ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, endsWith_empty hr⟩
  have hsum : ∑ A ∈ K, (-1 : ℤ) ^ A.card = 0 := by
    have := endSum_eq r.length S h r rfl hr
    rw [if_neg hne] at this
    exact this
  have e1 : ∀ A ∈ (Finset.univ : Finset (Finset Θ)).filter
      (fun A => A.Nonempty ∧ Cube S (vec r) A),
      (-1 : ℤ) ^ (A.card + 1) * (fiber S r A : ℤ) =
        if EndsWith S r A then (-1 : ℤ) ^ (A.card + 1) else 0 := by
    intro A hA
    rw [fiber_cone cancel hr (Finset.mem_filter.mp hA).2.2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  have e2 : ((Finset.univ : Finset (Finset Θ)).filter
      (fun A => A.Nonempty ∧ Cube S (vec r) A)).filter (EndsWith S r) = K.erase ∅ := by
    ext A
    simp only [hK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hA, -⟩, hE⟩
      exact ⟨hA.ne_empty, hE⟩
    · rintro ⟨hA, hE⟩
      exact ⟨⟨Finset.nonempty_iff_ne_empty.mpr hA, hE.1⟩, hE⟩
  rw [e2]
  have h1 := Finset.add_sum_erase K (fun A => (-1 : ℤ) ^ A.card) h0
  simp only [Finset.card_empty, pow_zero, hsum] at h1
  simp only [pow_succ, mul_neg_one, Finset.sum_neg_distrib]
  linarith

variable (S) in
/-- The count recursion over the legal cubes holds under the forward cube axiom. -/
theorem I2_of_forward [Fintype Θ] (h : ForwardCube S) : I2 S :=
  I2_of_I2Local S (I2Local_of_forward S h)

/-! ## Meets of prefix classes

The meet of the prefix classes of two runs: if both have a first step `e`, it is `e` followed by
the meet seen from `e a`; otherwise it is the empty run. A common prefix `n` passes to the system
seen from `e`: as `n / e` if `e` occurs in `n`, as `n` itself if not (then `e` moves to the front
of `n`). -/

omit [DecidableEq Θ] in
/-- The first occurrence of a letter is unique. -/
theorem first_unique {e : Θ} :
    ∀ {p p' t t' : List Θ}, p ++ e :: t = p' ++ e :: t' → e ∉ p → e ∉ p' →
      p = p' ∧ t = t'
  | [], [], t, t', h, _, _ => by simpa using h
  | [], x :: p', t, t', h, _, h' => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (h' (by simp [h.1])).elim
  | x :: p, [], t, t', h, h0, _ => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact (h0 (by simp [h.1])).elim
  | x :: p, y :: p', t, t', h, h0, h' => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := first_unique h (fun hm => h0 (List.mem_cons_of_mem _ hm))
        (fun hm => h' (List.mem_cons_of_mem _ hm))
      exact ⟨by rw [this.1], this.2⟩

/-- Two runs without a common first step have the empty run as greatest common prefix. -/
theorem meet_of_no_first {a b : List Θ} (ha : IsRun S a)
    (hno : ∀ e a' b', Flips S a (e :: a') → Flips S b (e :: b') → False) :
    ∃ m, IsRun S m ∧ Below S m a ∧ Below S m b ∧
      ∀ n, Below S n a → Below S n b → Below S n m := by
  refine ⟨[], isRun_of_prefix ha (List.nil_prefix), ⟨a, ReflTransGen.refl⟩,
    ⟨b, ReflTransGen.refl⟩, fun n hna hnb => ?_⟩
  cases n with
  | nil => exact ⟨[], ReflTransGen.refl⟩
  | cons f n =>
    obtain ⟨z1, h1⟩ := hna
    obtain ⟨z2, h2⟩ := hnb
    exact (hno f (n ++ z1) (n ++ z2) (flips_symm h1) (flips_symm h2)).elim

/-- Any two runs have a greatest common prefix class. -/
theorem meets_aux :
    ∀ (k : ℕ) (S : VSys Θ), ForwardCube S → ∀ a b : List Θ, a.length ≤ k →
    IsRun S a → IsRun S b → ∃ m, IsRun S m ∧ Below S m a ∧ Below S m b ∧
      ∀ n, Below S n a → Below S n b → Below S n m := by
  intro k
  induction k with
  | zero =>
    intro S _ a b hk ha _
    refine meet_of_no_first ha fun e a' b' hae _ => ?_
    have := (perm_of_vec (flips_vec hae)).length_eq
    simp at this
    omega
  | succ k ih =>
    intro S h a b hk ha hb
    by_cases hc : ∃ e a' b', Flips S a (e :: a') ∧ Flips S b (e :: b')
    · obtain ⟨e, a', b', hae, hbe⟩ := hc
      have hea : IsRun S (e :: a') := flips_isRun ha hae
      have heb : IsRun S (e :: b') := flips_isRun hb hbe
      have he0 : IsRun S [e] := isRun_of_prefix hea (by simp)
      have hlen : a'.length ≤ k := by
        have := (perm_of_vec (flips_vec hae)).length_eq
        simp at this
        omega
      obtain ⟨m', hm', hm'a, hm'b, hmax⟩ := ih _ (forwardCube_shift h he0) a' b' hlen
        (isRun_shift_of_cons hea) (isRun_shift_of_cons heb)
      refine ⟨e :: m', (isRun_append_iff (z := [e])).mpr ⟨he0, hm'⟩, ?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := hm'a
        exact ⟨v, (flips_append_left (z := [e]) he0 hv).trans (flips_symm hae)⟩
      · obtain ⟨v, hv⟩ := hm'b
        exact ⟨v, (flips_append_left (z := [e]) he0 hv).trans (flips_symm hbe)⟩
      · rintro n ⟨z1, hz1⟩ ⟨z2, hz2⟩
        have hn : IsRun S n :=
          isRun_of_prefix (flips_isRun ha (flips_symm hz1)) (List.prefix_append _ _)
        obtain ⟨w1, ⟨p1, t1, he1, hp1, rfl, -⟩, hf1⟩ :=
          resid_flips h hea ((flips_symm hae).trans (flips_symm hz1))
        obtain ⟨w2, ⟨p2, t2, he2, hp2, rfl, -⟩, hf2⟩ :=
          resid_flips h heb ((flips_symm hbe).trans (flips_symm hz2))
        by_cases hen : e ∈ n
        · obtain ⟨q, rfl, rfl⟩ : ∃ q, n = p1 ++ e :: q ∧ t1 = q ++ z1 := by
            rcases List.append_eq_append_iff.mp he1 with ⟨c, rfl, -⟩ | ⟨c, rfl, hc⟩
            · exact (hp1 (List.mem_append_left _ hen)).elim
            · rcases List.cons_eq_append_iff.mp hc with ⟨rfl, -⟩ | ⟨c', rfl, rfl⟩
              · exact (hp1 (by simpa using hen)).elim
              · exact ⟨c', rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := first_unique (by simpa using he2) hp1 hp2
          obtain ⟨v, hv⟩ := hmax (p1 ++ q) ⟨z1, by simpa using flips_symm hf1⟩
            ⟨z2, by simpa using flips_symm hf2⟩
          have hrun' := flips_isRun hm' (flips_symm hv)
          have hrun2 : IsRun S (e :: (p1 ++ (q ++ v))) := by
            simpa using (isRun_append_iff (z := [e])).mpr ⟨he0, hrun'⟩
          have hrun1 : IsRun S (p1 ++ e :: (q ++ v)) := by
            have := isRun_append_perm (u := e :: (p1 ++ q)) (u' := p1 ++ e :: q) (v := v)
              (by simpa using hrun2) hn List.perm_middle
            simpa using this
          have lad := flips_ladder hp1 hrun1 hrun2
          have lift := flips_append_left (z := [e]) he0 hv
          exact ⟨v, by simpa using lad.trans (by simpa using lift)⟩
        · obtain ⟨c1, rfl, rfl⟩ : ∃ c, p1 = n ++ c ∧ z1 = c ++ e :: t1 := by
            rcases List.append_eq_append_iff.mp he1 with ⟨c, rfl, hc⟩ | ⟨c, hn1, hc⟩
            · exact ⟨c, rfl, hc⟩
            · rcases List.cons_eq_append_iff.mp hc with ⟨rfl, hc'⟩ | ⟨c', rfl, -⟩
              · exact ⟨[], by simpa using hn1.symm, by simpa using hc'⟩
              · exact (hen (by rw [hn1]; simp)).elim
          obtain ⟨c2, rfl, rfl⟩ : ∃ c, p2 = n ++ c ∧ z2 = c ++ e :: t2 := by
            rcases List.append_eq_append_iff.mp he2 with ⟨c, rfl, hc⟩ | ⟨c, hn1, hc⟩
            · exact ⟨c, rfl, hc⟩
            · rcases List.cons_eq_append_iff.mp hc with ⟨rfl, hc'⟩ | ⟨c', rfl, -⟩
              · exact ⟨[], by simpa using hn1.symm, by simpa using hc'⟩
              · exact (hen (by rw [hn1]; simp)).elim
          obtain ⟨v, hv⟩ := hmax n ⟨c1 ++ t1, by simpa using flips_symm hf1⟩
            ⟨c2 ++ t2, by simpa using flips_symm hf2⟩
          have hrun' := flips_isRun hm' (flips_symm hv)
          have hrun2 : IsRun S (e :: (n ++ v)) := (isRun_append_iff (z := [e])).mpr ⟨he0, hrun'⟩
          have hne1 : IsRun S (n ++ [e]) := isRun_append_singleton.mpr ⟨hn,
            legal_of_vec_eq (isRun_legal (isRun_of_prefix hrun2 (show e :: n <+: _ by simp)))
              (vec_perm (List.perm_append_singleton e n).symm)⟩
          have hrun1 : IsRun S (n ++ e :: v) := by
            have := isRun_append_perm (u := e :: n) (u' := n ++ [e]) (v := v)
              (by simpa using hrun2) hne1 (List.perm_append_singleton e n)
            simpa using this
          have lad := flips_ladder hen hrun1 hrun2
          have lift := flips_append_left (z := [e]) he0 hv
          exact ⟨e :: v, lad.trans lift⟩
    · exact meet_of_no_first ha fun e a' b' hae hbe => hc ⟨e, a', b', hae, hbe⟩

variable (S) in
/-- The forward cube axiom gives meets of prefix classes. -/
theorem hasMeets_of_forward (h : ForwardCube S) : HasMeets S := by
  intro r a b hr ha hb
  have hra : IsRun S a := by
    obtain ⟨v, hv⟩ := ha
    exact isRun_of_prefix (flips_isRun hr (flips_symm hv)) (List.prefix_append _ _)
  have hrb : IsRun S b := by
    obtain ⟨v, hv⟩ := hb
    exact isRun_of_prefix (flips_isRun hr (flips_symm hv)) (List.prefix_append _ _)
  obtain ⟨m, -, hma, hmb, hmax⟩ := meets_aux a.length S h a b le_rfl hra hrb
  exact ⟨m, hma, hmb, hmax⟩

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.down_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_add

/-- info: 'Minerva.Process.Cubes.down_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_down

/-- info: 'Minerva.Process.Cubes.eq_singleton_of_toFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eq_singleton_of_toFinset

/-- info: 'Minerva.Process.Cubes.endsWith_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_pos

/-- info: 'Minerva.Process.Cubes.endsWith_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_flips

/-- info: 'Minerva.Process.Cubes.endsWith_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_nil_iff

/-- info: 'Minerva.Process.Cubes.endsWith_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_last

/-- info: 'Minerva.Process.Cubes.exists_last_of_endsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.exists_last_of_endsWith

/-- info: 'Minerva.Process.Cubes.endsWith_cons_of_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_cons_of_shift

/-- info: 'Minerva.Process.Cubes.endsWith_shift_of_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_shift_of_cons

/-- info: 'Minerva.Process.Cubes.endsWith_insert_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_insert_iff

/-- info: 'Minerva.Process.Cubes.endSum_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endSum_congr

/-- info: 'Minerva.Process.Cubes.endSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endSum_eq

/-- info: 'Minerva.Process.Cubes.I2Local_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2Local_of_forward

/-- info: 'Minerva.Process.Cubes.I2_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_forward

/-- info: 'Minerva.Process.Cubes.first_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.first_unique

/-- info: 'Minerva.Process.Cubes.meet_of_no_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.meet_of_no_first

/-- info: 'Minerva.Process.Cubes.meets_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.meets_aux

/-- info: 'Minerva.Process.Cubes.hasMeets_of_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.hasMeets_of_forward
