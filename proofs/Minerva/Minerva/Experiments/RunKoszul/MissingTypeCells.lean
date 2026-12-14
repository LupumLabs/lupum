import Minerva.Experiments.RunKoszul.FirstStepCancellation
import Minerva.Experiments.RunKoszul.TwoStageHomotopy

/-!
# The cells of `K(0, t)` with one forward-failure type absent

The two cone directions of the missing-type theorem, on `K(0, t)`.

* `dir₁ i j k κ`: `j` if `j` is a first letter of `κ`, else `k` if `k` is, else `i`.
  `dir₂ i j k κ`: `k` if `j` is a first letter of `κ`, else `dir₁ i j k κ`.
* `uniqueExtensions_dir₁`, `uniqueExtensions_dir₂`: with `ThreeDirections i j k` and
  `NoType S j k`, `UniqueExtensions` holds for both.
* `bad_structure`: with `ThreeDirections i j k`, `NoType S j k` and `t ≠ 0`, a cell without
  `ContainsOrExtends dir₁` has `ContainsOrExtends dir₂`, and so does every extension by `dir₁` of
  each of its faces.
* `defect_mem`: with the same hypotheses, `1 - kbd ∘ coneMap dir₁ - coneMap dir₁ ∘ kbd` sends
  every cell into `containsOrExtendsSpan dir₂`.
-/

namespace Minerva.Experiments.RunKoszul

open Minerva.Process.Cubes Relation

variable {Θ : Type*} [LinearOrder Θ] {S : VSys Θ} {t : Θ → ℕ}

open Classical in
/-- The first cone direction of a class: `j` if it is a first letter, else `k` if it is, else
`i`. -/
noncomputable def dir₁ (i j k : Θ) (κ : Class S t) : Θ :=
  if j ∈ firsts κ then j else if k ∈ firsts κ then k else i

open Classical in
/-- The second cone direction: `k` when `j` is a first letter, else the first one. -/
noncomputable def dir₂ (i j k : Θ) (κ : Class S t) : Θ :=
  if j ∈ firsts κ then k else dir₁ i j k κ

variable {i j k : Θ}

/-! ## Small helpers -/

private theorem flips_of_eq {T T' : VSys Θ} (e : T = T') {u v : List Θ} (h : Flips T u v) :
    Flips T' u v := e ▸ h

private theorem up_single (a : Θ) : up 0 {a} = vec [a] :=
  up_zero_eq_vec (List.nodup_singleton a) (by simp)

private theorem up_nil : up (0 : Θ → ℕ) ∅ = vec [] :=
  up_zero_eq_vec List.nodup_nil List.toFinset_nil

private theorem shift_up_empty : S.shift (up 0 ∅) = S := by
  have e : up (0 : Θ → ℕ) ∅ = 0 := by
    funext x
    simp [up]
  rw [e, shift_zero_self]

private theorem legal_swap2 {a b : Θ} (h : S.legal (vec [a, b])) : S.legal (vec [b, a]) :=
  legal_of_vec_eq h (vec_perm (List.Perm.swap b a []))

private theorem facet (b : KCell S t) (a : Θ) : StartCube S (b.A.erase a) :=
  fun B hB => b.cube B (hB.trans (Finset.erase_subset a b.A))

private theorem startCube_one {a : Θ} (h0 : S.legal (vec [])) (ha : S.legal (vec [a])) :
    StartCube S {a} := by
  refine startCube_of_erase (by rw [up_single]; exact ha) fun x hx => ?_
  rw [Finset.mem_singleton.mp hx, Finset.erase_singleton]
  intro B hB
  rw [Finset.subset_empty.mp hB, up_nil]
  exact h0

private theorem startCube_two {a b : Θ} (hab : a ≠ b) (h0 : S.legal (vec []))
    (ha : S.legal (vec [a])) (hb : S.legal (vec [b])) (h2 : S.legal (vec [a, b])) :
    StartCube S {a, b} := by
  refine startCube_of_erase (by rw [up_zero_pair hab]; exact h2) fun x hx => ?_
  rcases Finset.mem_insert.mp hx with hx | hx
  · rw [hx, erase_pair_left hab]
    exact startCube_one h0 hb
  · rw [Finset.mem_singleton.mp hx, erase_pair_right hab]
    exact startCube_one h0 ha

private theorem startCube_three {a b c : Θ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : S.legal (vec [])) (ha : S.legal (vec [a])) (hb : S.legal (vec [b]))
    (hc : S.legal (vec [c])) (hab2 : S.legal (vec [a, b])) (hac2 : S.legal (vec [a, c]))
    (hbc2 : S.legal (vec [b, c])) (habc : S.legal (vec [a, b, c])) : StartCube S {a, b, c} := by
  refine startCube_of_erase ?_ fun x hx => ?_
  · rw [up_zero_eq_vec (l := [a, b, c]) (by simp [hab, hac, hbc]) (by simp)]
    exact habc
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · rw [hx, erase_triple_a hab hac]
      exact startCube_two hbc h0 hb hc hbc2
    · rw [hx, erase_triple_b hab hbc]
      exact startCube_two hac h0 ha hc hac2
    · rw [hx, erase_triple_c hac hbc]
      exact startCube_two hab h0 ha hb hab2

/-- The cube after `x` on `{a, b, c}` is legal except possibly at `x + e a + e c` (a copy of the
private `cube_words` of `FirstStepCancellation`). -/
private theorem cube_words₀ {x : List Θ} {a b c : Θ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hx : IsRun S x) (ha : S.legal (vec (x ++ [a]))) (hb : S.legal (vec (x ++ [b])))
    (hc : S.legal (vec (x ++ [c]))) (hab' : S.legal (vec (x ++ [a, b])))
    (hbc' : S.legal (vec (x ++ [b, c]))) (habc : S.legal (vec (x ++ [a, b, c]))) :
    ∀ A ⊆ ({a, b, c} : Finset Θ), A ≠ {a, c} → S.legal (up (vec x) A) := by
  have h0 : S.legal (vec (x ++ [])) := by rw [List.append_nil]; exact isRun_legal hx
  intro A hA hne
  have hnd : ([a, b, c].filter fun z => decide (z ∈ A)).Nodup :=
    List.Nodup.filter _ (by simp [hab, hbc, hac])
  have hlA : ([a, b, c].filter fun z => decide (z ∈ A)).toFinset = A := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
    have := hA hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact this
  rw [up_eq_vec hnd hlA]
  by_cases h1 : a ∈ A <;> by_cases h2 : b ∈ A <;> by_cases h3 : c ∈ A <;>
    simp only [List.filter_cons, List.filter_nil, h1, h2, h3, decide_true, decide_false,
      if_true, if_false, Bool.false_eq_true] <;>
    first
    | assumption
    | exfalso
      apply hne
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        have := hA hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz h2
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact h1
        · exact h3

/-- With type `{a, c}` absent, the vertex `x + e a + e c` of a cube legal elsewhere is legal (a
copy of the private `legal_of_noType` of `FirstStepCancellation`). -/
private theorem legal_of_noType₀ {a b c : Θ} (h : NoType S a c) (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) {x : List Θ} (hx : IsRun S x) (ha : S.legal (vec (x ++ [a])))
    (hb : S.legal (vec (x ++ [b]))) (hc : S.legal (vec (x ++ [c])))
    (hab' : S.legal (vec (x ++ [a, b]))) (hbc' : S.legal (vec (x ++ [b, c])))
    (habc : S.legal (vec (x ++ [a, b, c]))) : S.legal (vec (x ++ [a, c])) := by
  rw [← up_eq_vec (A := {a, c}) (by simp [hac]) (by simp)]
  by_contra hn
  exact h _ ⟨x, hx, rfl⟩ b ⟨hab, hbc, hac, cube_words₀ hab hbc hac hx ha hb hc hab' hbc' habc, hn⟩

/-- First steps `j` and `k` cancel above a legal start cube. -/
private theorem cancel_at (h3 : ThreeDirections i j k) (h : NoType S j k) {B : Finset Θ}
    (hB : StartCube S B) : CancelDir (S.shift (up 0 B)) j ∧ CancelDir (S.shift (up 0 B)) k := by
  rw [← vec_toList B]
  exact cancel_absent h3 (noType_shift h (isRun_toList hB))

private theorem dir₁_j {κ : Class S t} (hj : j ∈ firsts κ) : dir₁ i j k κ = j := by
  simp [dir₁, hj]

private theorem dir₁_k {κ : Class S t} (hj : j ∉ firsts κ) (hk : k ∈ firsts κ) :
    dir₁ i j k κ = k := by
  simp [dir₁, hj, hk]

private theorem dir₁_i {κ : Class S t} (hj : j ∉ firsts κ) (hk : k ∉ firsts κ) :
    dir₁ i j k κ = i := by
  simp [dir₁, hj, hk]

private theorem dir₂_j {κ : Class S t} (hj : j ∈ firsts κ) : dir₂ i j k κ = k := by
  simp [dir₂, hj]

private theorem dir₂_nj {κ : Class S t} (hj : j ∉ firsts κ) : dir₂ i j k κ = dir₁ i j k κ := by
  simp [dir₂, hj]

/-- A set of directions without `j` is one of `∅`, `{i}`, `{k}`, `{i, k}`. -/
private theorem sub_cases (h3 : ThreeDirections i j k) {A : Finset Θ} (hj : j ∉ A) :
    A = ∅ ∨ A = {i} ∨ A = {k} ∨ A = {i, k} := by
  have key : ∀ x ∈ A, x = i ∨ x = k := fun x hx => by
    rcases h3.cover x with e | e | e
    · exact Or.inl e
    · exact (hj (e ▸ hx)).elim
    · exact Or.inr e
  by_cases hi : i ∈ A <;> by_cases hk : k ∈ A
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨key x, fun hx => hx.elim (fun e => e ▸ hi) (fun e => e ▸ hk)⟩
  · refine Or.inr (Or.inl ?_)
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => (key x hx).resolve_right fun e => hk (e ▸ hx), fun e => e ▸ hi⟩
  · refine Or.inr (Or.inr (Or.inl ?_))
    ext x
    simp only [Finset.mem_singleton]
    exact ⟨fun hx => (key x hx).resolve_left fun e => hi (e ▸ hx), fun e => e ▸ hk⟩
  · refine Or.inl ?_
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    rcases key x hx with e | e
    · exact hi (e ▸ hx)
    · exact hk (e ▸ hx)

/-! ## Cells and their composites -/

/-- The composite of a cell is the cube in front of the tail. -/
private theorem comp_mk_flips {A : Finset Θ} (hc : StartCube S A) (hp : ∀ x ∈ A, 0 < t x)
    (y : RunsTo (S.shift (up 0 A)) (down t A)) :
    Flips S (Quot.out (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t).comp).1 (A.toList ++ y.1) := by
  have e : (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t).comp = Quot.mk _ (startRun hc hp y) := rfl
  rw [e]
  exact mk_eq_iff.mp (Quot.out_eq (Quot.mk _ (startRun hc hp y) : Class S t))

/-- The composite of a cell is a facet of the cube, then a step, in front of the tail. -/
private theorem comp_face_flips {A : Finset Θ} (hc : StartCube S A) (hp : ∀ x ∈ A, 0 < t x)
    (y : RunsTo (S.shift (up 0 A)) (down t A)) {a : Θ} (ha : a ∈ A) :
    Flips S (Quot.out (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t).comp).1
      ((A.erase a).toList ++ a :: y.1) := by
  have e := KCell.comp_face (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t) ha
  rw [KCell.face_mk hc hp y ha] at e
  rw [← e]
  exact comp_mk_flips _ _ _

/-- Two equal cells have the same cube and flip-related tails. -/
private theorem flips_of_cell_eq {A₁ A₂ : Finset Θ} {c₁ : StartCube S A₁} {c₂ : StartCube S A₂}
    {p₁ : ∀ x ∈ A₁, 0 < t x} {p₂ : ∀ x ∈ A₂, 0 < t x}
    {y₁ : RunsTo (S.shift (up 0 A₁)) (down t A₁)} {y₂ : RunsTo (S.shift (up 0 A₂)) (down t A₂)}
    (h : (⟨A₁, c₁, p₁, Quot.mk _ y₁⟩ : KCell S t) = ⟨A₂, c₂, p₂, Quot.mk _ y₂⟩) :
    A₁ = A₂ ∧ Flips (S.shift (up 0 A₁)) y₁.1 y₂.1 := by
  have hA : A₁ = A₂ := congrArg KCell.A h
  subst hA
  rw [KCell.mk.injEq] at h
  exact ⟨rfl, mk_eq_iff.mp (eq_of_heq h.2)⟩

/-- A cell extends by a first letter `e` of its tail when the cube grown by `e` is legal. -/
private theorem ext_of_first {A : Finset Θ} (hc : StartCube S A) (hp : ∀ x ∈ A, 0 < t x)
    (y : RunsTo (S.shift (up 0 A)) (down t A)) {e : Θ} (he : e ∉ A)
    (hce : StartCube S (insert e A)) {w : List Θ} (hw : Flips (S.shift (up 0 A)) y.1 (e :: w)) :
    ∃ b', ExtendsBy e (⟨A, hc, hp, Quot.mk _ y⟩ : KCell S t) b' := by
  have hrun : IsRun (S.shift (up 0 A)) (e :: w) := flips_isRun y.2.1 hw
  have hvec : vec (e :: w) = down t A := (flips_vec hw).symm.trans y.2.2
  have hte : 0 < t e := by
    have h1 : 0 < vec (e :: w) e := by simp [vec]
    rw [hvec] at h1
    simpa [down, he] using h1
  have hp' : ∀ x ∈ insert e A, 0 < t x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact hte
    · exact hp x hx
  have hmem : e ∈ insert e A := Finset.mem_insert_self e A
  have hup : up 0 A + vec [e] = up 0 (insert e A) := by
    have h1 := up_erase_add hmem
    rwa [Finset.erase_insert he] at h1
  have hw' : IsRun (S.shift (up 0 (insert e A))) w := by
    rw [← hup, ← shift_shift]
    exact isRun_shift_of_cons hrun
  have hwv : vec w = down t (insert e A) := by
    have h1 := down_erase (t := t) hmem (hp' e hmem)
    rw [Finset.erase_insert he] at h1
    have h2 : vec [e] + vec w = down t A := by
      rw [← vec_cons]
      exact hvec
    exact add_left_cancel (h2.trans h1.symm)
  refine ⟨⟨insert e A, hce, hp', Quot.mk _ ⟨w, hw', hwv⟩⟩, hmem, ?_⟩
  rw [KCell.face_mk hce hp' ⟨w, hw', hwv⟩ hmem]
  refine KCell.eq_of_flips (Finset.erase_insert he) _ _ _ _ _ _ ?_
  show Flips (S.shift (up 0 ((insert e A).erase e))) (e :: w) y.1
  rw [Finset.erase_insert he]
  exact flips_symm hw

/-- A cell is fixed by its `a`-face when every first letter of the facet's tail `a d` is `a`. -/
private theorem eq_of_face_only {b b' : KCell S t} {a : Θ} (ha : a ∈ b.A) (ha' : a ∈ b'.A)
    (hf : b.face a = b'.face a)
    (honly : ∀ e w, Flips S (Quot.out b.comp).1 ((b.A.erase a).toList ++ e :: w) → e = a) :
    b = b' := by
  obtain ⟨A, hc0, hp, d⟩ := b
  obtain ⟨A', hc0', hp', d'⟩ := b'
  induction d using Quot.ind with
  | mk y =>
  induction d' using Quot.ind with
  | mk y' =>
  simp only at ha ha' honly
  rw [KCell.face_mk hc0 hp y ha, KCell.face_mk hc0' hp' y' ha'] at hf
  obtain ⟨hAe, hfl⟩ := flips_of_cell_eq hf
  have hA : A = A' := by rw [← Finset.insert_erase ha, hAe, Finset.insert_erase ha']
  subst hA
  have hfl' : Flips (S.shift (up 0 (A.erase a))) (a :: y.1) (a :: y'.1) := hfl
  have hB : StartCube S (A.erase a) := fun B hB => hc0 B (hB.trans (Finset.erase_subset a A))
  have honly' : ∀ e w, Flips (S.shift (up 0 (A.erase a))) (a :: y.1) (e :: w) → e = a := by
    intro e w hew
    exact honly e w ((comp_face_flips hc0 hp y ha).trans
      (flips_append_left (isRun_toList hB) (by rw [vec_toList]; exact hew)))
  have h2 := flips_tail_of_only_first hfl' honly'
  rw [shift_shift, up_erase_add ha] at h2
  exact KCell.eq_of_flips rfl hc0 hc0' hp hp' y y' h2

/-- The empty cell extends by every first letter of its class. -/
private theorem empty_ext {b : KCell S t} (hA : b.A = ∅) {e : Θ} (he : e ∈ firsts b.comp) :
    ∃ b', ExtendsBy e b b' := by
  have hrun : IsRun S (Quot.out b.comp).1 := (Quot.out b.comp).2.1
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at hA
  subst hA
  obtain ⟨w, hw⟩ := mem_firsts.mp he
  have h1 := comp_mk_flips hc hp y
  rw [Finset.toList_empty, List.nil_append] at h1
  have hce : StartCube S (insert e ∅) := startCube_single hrun ⟨w, hw⟩
  exact ext_of_first hc hp y (Finset.notMem_empty e) hce
    (flips_of_eq shift_up_empty.symm ((flips_symm h1).trans hw))

/-- A `{c}`-cell whose class has a run not starting with `c`: its tail has a first letter
`e ≠ c` that is a first letter of the class, and the cell extends by `e`. -/
private theorem single_exit {b : KCell S t} {c : Θ} (hA : b.A = {c}) {r : List Θ}
    (hr : Flips S (Quot.out b.comp).1 r) (hrc : ∀ z, r ≠ c :: z) :
    ∃ e, e ≠ c ∧ e ∈ firsts b.comp ∧ ∃ b', ExtendsBy e b b' := by
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at hA
  subst hA
  have h1 := comp_mk_flips hc hp y
  rw [Finset.toList_singleton, List.singleton_append] at h1
  obtain ⟨e, z, hec, hz, hr1, hr2⟩ :=
    exists_front_swap_of_flips_of_head_ne ((flips_symm h1).trans hr) hrc
  have hc1 : IsRun S [c] := isRun_of_prefix hr1 (by simp)
  have hfe : Flips S (Quot.out (⟨{c}, hc, hp, Quot.mk _ y⟩ : KCell S t).comp).1 (e :: c :: z) :=
    (h1.trans (flips_append_left (z := [c]) hc1 hz)).tail
      (Flip.mk [] z c e (Ne.symm hec) hr1 hr2)
  refine ⟨e, hec, mem_firsts.mpr ⟨c :: z, hfe⟩, ext_of_first (w := z) hc hp y ?_ ?_ ?_⟩
  · exact fun hm => hec (Finset.mem_singleton.mp hm)
  · exact startCube_two hec (isRun_legal (isRun_of_prefix hr1 List.nil_prefix))
      (isRun_legal (isRun_of_prefix hr2 (by simp))) (isRun_legal hc1)
      (isRun_legal (isRun_of_prefix hr2 (by simp)))
  · exact flips_of_eq (by rw [up_single]) hz

/-- With type `{c, e}` absent, a `{c}`-cell whose class has first letter `e` extends by `e`. -/
private theorem pair_ext {c e : Θ} (h3 : ThreeDirections i c e) (h : NoType S c e) {b : KCell S t}
    (hA : b.A = {c}) (he : e ∈ firsts b.comp) : ∃ T, ExtendsBy e b T := by
  have hcf : c ∈ firsts b.comp :=
    b.A_subset_firsts (by rw [hA]; exact Finset.mem_singleton_self c)
  have hrun : IsRun S (Quot.out b.comp).1 := (Quot.out b.comp).2.1
  obtain ⟨w, hw⟩ := pair_prefix h3 h hrun (mem_firsts.mp hcf) (mem_firsts.mp he)
  have le : S.legal (vec [e]) := legal_single_of_first hrun (mem_firsts.mp he)
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  simp only at hA
  subst hA
  have h1 := comp_mk_flips hc hp y
  rw [Finset.toList_singleton, List.singleton_append] at h1
  have hcew : IsRun S (c :: e :: w) := flips_isRun hrun hw
  have hcan := (cancel_absent h3 h).1 y.1 (e :: w) ((flips_symm h1).trans hw)
  refine ext_of_first hc hp y (fun hm => h3.jk (Finset.mem_singleton.mp hm).symm) ?_
    (flips_of_eq (by rw [up_single]) hcan)
  exact startCube_two h3.jk.symm (isRun_legal (isRun_of_prefix hcew List.nil_prefix)) le
    (isRun_legal (isRun_of_prefix hcew (by simp)))
    (legal_swap2 (isRun_legal (isRun_of_prefix hcew (by simp))))

/-- An `{i, k}`-cell that does not extend by `j`: its `k`-face does not extend by `j` either. -/
private theorem no_ext_ik (h3 : ThreeDirections i j k) (h : NoType S j k) {b : KCell S t}
    (hA : b.A = {i, k}) (hj : j ∈ firsts b.comp) (hng : ¬ ∃ T, ExtendsBy j b T) (b' : KCell S t) :
    ¬ ExtendsBy j (b.face k) b' := by
  rintro ⟨hjb', hface⟩
  apply hng
  have hrun : IsRun S (Quot.out b.comp).1 := (Quot.out b.comp).2.1
  have lj : S.legal (vec [j]) := legal_single_of_first hrun (mem_firsts.mp hj)
  obtain ⟨A, hc, hp, d⟩ := b
  induction d using Quot.ind with
  | mk y =>
  obtain ⟨A', hc', hp', d'⟩ := b'
  induction d' using Quot.ind with
  | mk y' =>
  simp only at hA hjb'
  subst hA
  have hk : k ∈ ({i, k} : Finset Θ) := by simp
  rw [KCell.face_mk hc hp y hk, KCell.face_mk hc' hp' y' hjb'] at hface
  obtain ⟨hAe, hfl⟩ := flips_of_cell_eq hface
  have hfl' : Flips (S.shift (vec [i])) (j :: y'.1) (k :: y.1) := by
    have h2 : Flips (S.shift (up 0 (A'.erase j))) (j :: y'.1) (k :: y.1) := hfl
    rwa [hAe, erase_pair_right h3.ik, up_single] at h2
  have h0 : S.legal (vec []) := by
    rw [← up_nil]
    exact hc ∅ (Finset.empty_subset _)
  have li : S.legal (vec [i]) := by
    rw [← up_single]
    exact hc {i} (by simp)
  have lk : S.legal (vec [k]) := by
    rw [← up_single]
    exact hc {k} (by simp)
  have lik : S.legal (vec [i, k]) := by
    rw [← up_zero_pair h3.ik]
    exact hc _ (Finset.Subset.refl _)
  have hi1 : IsRun S [i] := isRun_of_startCube hc (List.nodup_singleton i) (by simp)
  have hik1 : IsRun S [i, k] := isRun_of_startCube hc (by simp [h3.ik]) (by simp)
  have hikr : IsRun S ([i, k] ++ y.1) :=
    isRun_append_iff.mpr ⟨hik1, by rw [← up_zero_pair h3.ik]; exact y.2.1⟩
  have hkr : IsRun (S.shift (vec [i])) (k :: y.1) :=
    isRun_shift_of_cons (a := i) (l := k :: y.1) hikr
  have hnt : NoType (S.shift (vec [i])) j k := noType_shift h hi1
  obtain ⟨v, hv⟩ := pair_prefix h3 hnt hkr ⟨y'.1, flips_symm hfl'⟩ ⟨y.1, ReflTransGen.refl⟩
  have hjkv : IsRun (S.shift (vec [i])) (j :: k :: v) := flips_isRun hkr hv
  have hflip : Flip (S.shift (vec [i])) (j :: k :: v) (k :: j :: v) :=
    Flip.mk [] v j k h3.jk hjkv (isRun_swap (u := []) hjkv (shift_legal_pair.mpr lik))
  have hcan := (cancel_absent h3 hnt).2 y.1 (j :: v) (hv.tail hflip)
  have hupik : vec [i] + vec [k] = up 0 {i, k} := by
    rw [up_zero_pair h3.ik, vec_cons i [k]]
  rw [shift_shift, hupik] at hcan
  have lij : S.legal (vec [i, j]) :=
    shift_legal_pair.mp (isRun_legal (isRun_of_prefix hjkv (by simp)))
  have lijk : S.legal (vec [i, j, k]) :=
    shift_legal_triple.mp (isRun_legal (isRun_of_prefix hjkv (by simp)))
  have ljik : S.legal (vec [j, i, k]) := legal_of_vec_eq lijk (vec_perm (List.Perm.swap j i [k]))
  have hnil : IsRun S [] := isRun_of_prefix hi1 List.nil_prefix
  have ljk : S.legal (vec [j, k]) :=
    legal_of_noType₀ (x := []) h h3.ij.symm h3.ik h3.jk hnil lj li lk (legal_swap2 lij) lik ljik
  have hcube : StartCube S (insert j {i, k}) :=
    startCube_three h3.ij.symm h3.jk h3.ik h0 lj li lk (legal_swap2 lij) ljk lik ljik
  have hjn : j ∉ ({i, k} : Finset Θ) := by simp [h3.ij.symm, h3.jk]
  exact ext_of_first hc hp y hjn hcube hcan

/-! ## The statements -/

/-- `UniqueExtensions` for the first cone direction. -/
theorem uniqueExtensions_dir₁ (h3 : ThreeDirections i j k) (h : NoType S j k) :
    UniqueExtensions (dir₁ (S := S) (t := t) i j k) := by
  intro b b' _ hv hv' hf
  by_cases hj : j ∈ firsts b.comp
  · rw [dir₁_j hj] at hv hv' hf
    exact KCell.eq_of_face hv hv' hf (cancel_at h3 h (facet b j)).1
  by_cases hk : k ∈ firsts b.comp
  · rw [dir₁_k hj hk] at hv hv' hf
    exact KCell.eq_of_face hv hv' hf (cancel_at h3 h (facet b k)).2
  rw [dir₁_i hj hk] at hv hv' hf
  have hAe : b.A.erase i = ∅ := by
    ext x
    simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
    intro hxi hx
    have hxF := b.A_subset_firsts hx
    rcases h3.cover x with e | e | e
    · exact hxi e
    · exact hj (e ▸ hxF)
    · exact hk (e ▸ hxF)
  refine eq_of_face_only hv hv' hf fun e w hew => ?_
  rw [hAe, Finset.toList_empty, List.nil_append] at hew
  have heF : e ∈ firsts b.comp := mem_firsts.mpr ⟨w, hew⟩
  rcases h3.cover e with he | he | he
  · exact he
  · exact (hj (he ▸ heF)).elim
  · exact (hk (he ▸ heF)).elim

/-- `UniqueExtensions` for the second cone direction. -/
theorem uniqueExtensions_dir₂ (h3 : ThreeDirections i j k) (h : NoType S j k) :
    UniqueExtensions (dir₂ (S := S) (t := t) i j k) := by
  intro b b' hcomp hv hv' hf
  by_cases hj : j ∈ firsts b.comp
  · rw [dir₂_j hj] at hv hv' hf
    exact KCell.eq_of_face hv hv' hf (cancel_at h3 h (facet b k)).2
  · rw [dir₂_nj hj] at hv hv' hf
    exact uniqueExtensions_dir₁ h3 h b b' hcomp hv hv' hf

/-- For `t ≠ 0`, a cell without `ContainsOrExtends dir₁` has `ContainsOrExtends dir₂`, and so does
every extension by `dir₁` of each of its faces. -/
theorem bad_structure (h3 : ThreeDirections i j k) (h : NoType S j k) (ht : t ≠ 0) (b : KCell S t)
    (hb : ¬ ContainsOrExtends (dir₁ i j k) b) :
    ContainsOrExtends (dir₂ i j k) b ∧
      ∀ a ∈ b.A, ∀ b', ExtendsBy (dir₁ i j k (b.face a).comp) (b.face a) b' →
        ContainsOrExtends (dir₂ i j k) b' := by
  by_cases hj : j ∈ firsts b.comp
  · have hb1 : j ∉ b.A := fun hm => hb (Or.inl (by rw [dir₁_j hj]; exact hm))
    have hb2 : ¬ ∃ T, ExtendsBy j b T := fun he => hb (Or.inr (by rw [dir₁_j hj]; exact he))
    have hfc : ∀ a ∈ b.A, dir₁ i j k (b.face a).comp = j := fun a ha => by
      rw [KCell.comp_face b ha, dir₁_j hj]
    have hbc : ∀ a ∈ b.A, ∀ b', ExtendsBy j (b.face a) b' → b'.comp = b.comp :=
      fun a ha b' hext => by rw [← KCell.comp_face b' hext.1, hext.2, KCell.comp_face b ha]
    rcases sub_cases h3 hb1 with hA | hA | hA | hA
    · exact (hb2 (empty_ext hA hj)).elim
    · -- an `{i}`-cell: its tail leaves `i` by `k`
      obtain ⟨w, hw⟩ := mem_firsts.mp hj
      obtain ⟨e, hei, hef, T, hT⟩ :=
        single_exit hA hw fun z hz => h3.ij (List.cons.inj hz).1.symm
      have hek : e = k := by
        rcases h3.cover e with he | he | he
        · exact absurd he hei
        · exact (hb2 ⟨T, he ▸ hT⟩).elim
        · exact he
      rw [hek] at hT hef
      refine ⟨Or.inr ⟨T, by rw [dir₂_j hj]; exact hT⟩, fun a ha b' hext => ?_⟩
      rw [hfc a ha] at hext
      have hb'c := hbc a ha b' hext
      have hai : a = i := by
        rw [hA] at ha
        exact Finset.mem_singleton.mp ha
      have hiA : i ∈ b.A := hai ▸ ha
      rw [hai] at hext
      have hA' : b'.A = {j} := by
        have h1 := congrArg KCell.A hext.2
        rw [KCell.face_A b' hext.1, KCell.face_A b hiA, hA, Finset.erase_singleton] at h1
        rw [← Finset.insert_erase hext.1, h1, Finset.insert_empty]
      obtain ⟨T', hT'⟩ := pair_ext h3 h hA' (by rw [hb'c]; exact hef)
      exact Or.inr ⟨T', by rw [hb'c, dir₂_j hj]; exact hT'⟩
    · exact (hb2 (pair_ext h3.swap (noType_comm.mp h) hA hj)).elim
    · -- an `{i, k}`-cell
      have hkA : k ∈ b.A := by
        rw [hA]
        simp
      refine ⟨Or.inl (by rw [dir₂_j hj]; exact hkA), fun a ha b' hext => ?_⟩
      rw [hfc a ha] at hext
      have hb'c := hbc a ha b' hext
      have ha2 : a = i ∨ a = k := by
        rw [hA] at ha
        simpa using ha
      rcases ha2 with hai | hak
      · have hiA : i ∈ b.A := hai ▸ ha
        rw [hai] at hext
        have h1 := congrArg KCell.A hext.2
        rw [KCell.face_A b' hext.1, KCell.face_A b hiA] at h1
        have hk' : k ∈ b'.A := by
          have hk1 : k ∈ b.A.erase i := Finset.mem_erase.mpr ⟨h3.ik.symm, hkA⟩
          rw [← h1] at hk1
          exact Finset.mem_of_mem_erase hk1
        exact Or.inl (by rw [hb'c, dir₂_j hj]; exact hk')
      · rw [hak] at hext
        exact (no_ext_ik h3 h hA hj hb2 b' hext).elim
  · exfalso
    apply hb
    have hjA : j ∉ b.A := fun hm => hj (b.A_subset_firsts hm)
    show dir₁ i j k b.comp ∈ b.A ∨ ∃ b', ExtendsBy (dir₁ i j k b.comp) b b'
    by_cases hk : k ∈ firsts b.comp
    · rw [dir₁_k hj hk]
      by_cases hkA : k ∈ b.A
      · exact Or.inl hkA
      right
      rcases sub_cases h3 hjA with hA | hA | hA | hA
      · exact empty_ext hA hk
      · obtain ⟨w, hw⟩ := mem_firsts.mp hk
        obtain ⟨e, hei, hef, T, hT⟩ :=
          single_exit hA hw fun z hz => h3.ik (List.cons.inj hz).1.symm
        rcases h3.cover e with he | he | he
        · exact absurd he hei
        · exact (hj (he ▸ hef)).elim
        · exact ⟨T, he ▸ hT⟩
      · exact (hkA (by rw [hA]; simp)).elim
      · exact (hkA (by rw [hA]; simp)).elim
    · rw [dir₁_i hj hk]
      by_cases hiA : i ∈ b.A
      · exact Or.inl hiA
      right
      have hiF : i ∈ firsts b.comp := by
        obtain ⟨x, hx⟩ := firsts_nonempty ht b.comp
        rcases h3.cover x with e | e | e
        · exact e ▸ hx
        · exact (hj (e ▸ hx)).elim
        · exact (hk (e ▸ hx)).elim
      rcases sub_cases h3 hjA with hA | hA | hA | hA
      · exact empty_ext hA hiF
      · exact (hiA (by rw [hA]; simp)).elim
      · exact (hk (b.A_subset_firsts (show k ∈ b.A by rw [hA]; simp))).elim
      · exact (hiA (by rw [hA]; simp)).elim

/-- For `t ≠ 0`, `1 - kbd ∘ coneMap dir₁ - coneMap dir₁ ∘ kbd` sends every cell into
`containsOrExtendsSpan dir₂`. -/
theorem defect_mem (h3 : ThreeDirections i j k) (h : NoType S j k) (ht : t ≠ 0) (b : KCell S t) :
    Finsupp.single b 1 - kbd (coneMap (dir₁ i j k) (Finsupp.single b 1)) -
      coneMap (dir₁ i j k) (kbd (Finsupp.single b 1)) ∈
        containsOrExtendsSpan (dir₂ (S := S) i j k) := by
  by_cases hg : ContainsOrExtends (dir₁ i j k) b
  · have hc := coneMap_contract (uniqueExtensions_dir₁ h3 h) (z := Finsupp.single b 1)
      (Finsupp.single_mem_supported ℤ (1 : ℤ) hg)
    rw [sub_sub, hc, sub_self]
    exact Submodule.zero_mem _
  · obtain ⟨hg2, hfaces⟩ := bad_structure h3 h ht b hg
    have h1 : coneMap (dir₁ i j k) (Finsupp.single b 1) = 0 := by
      simp only [coneMap, Finsupp.linearCombination_single, one_smul]
      unfold coneCell
      rw [dif_neg fun hh => hg (Or.inr hh.2)]
    rw [h1, map_zero, sub_zero, kbd_single, cellBd, map_sum]
    refine Submodule.sub_mem _ (Finsupp.single_mem_supported ℤ (1 : ℤ) hg2)
      (Submodule.sum_mem _ fun a ha => ?_)
    rw [map_zsmul]
    refine Submodule.smul_mem _ _ ?_
    simp only [coneMap, Finsupp.linearCombination_single, one_smul]
    exact coneCell_mem_containsOrExtendsSpan (hfaces a ha)

end Minerva.Experiments.RunKoszul

/-- info: 'Minerva.Experiments.RunKoszul.uniqueExtensions_dir₁' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.uniqueExtensions_dir₁

/-- info: 'Minerva.Experiments.RunKoszul.uniqueExtensions_dir₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.uniqueExtensions_dir₂

/-- info: 'Minerva.Experiments.RunKoszul.bad_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.bad_structure

/-- info: 'Minerva.Experiments.RunKoszul.defect_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.defect_mem
