import Minerva.Process.Cubes.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vector systems: the local count gives the count; cones with cancellation count locally

`I2_of_I2Local`: if the ending cubes of every class, counted with their fibers, have Euler
characteristic one (`I2Local`), the number of classes satisfies the count recursion over legal
cubes (`I2`); a double count of the fibers. `I2Local_of_cone`: a system whose ending cubes form a
cone (`Cone`) and whose last steps cancel (`RightCancel`) satisfies `I2Local`; a sign-reversing
involution on the ending cubes.

Word lemmas: a flip keeps the vector and both ends are runs; flips append on the right; inside a
legal cube every order of the cube letters is a run and any two orders are joined by flips.
Class lemmas: runs to `t` are finitely many; appending the cube maps the classes at `down t A` to
those at `t`, and `fiber` is the size of a fiber of that map. -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-! ## Words -/

theorem isRun_of_prefix {r z : List Θ} (hr : IsRun S r) (h : z <+: r) : IsRun S z :=
  fun u hu => hr u ((List.mem_inits u r).mpr (((List.mem_inits u z).mp hu).trans h))

theorem isRun_legal {r : List Θ} (hr : IsRun S r) : S.legal (vec r) :=
  hr r ((List.mem_inits r r).mpr (List.prefix_refl r))

theorem flip_symm {a b : List Θ} (h : Flip S a b) : Flip S b a := by
  cases h with
  | mk u w i j hij h1 h2 => exact Flip.mk u w j i (Ne.symm hij) h2 h1

theorem flip_perm {a b : List Θ} (h : Flip S a b) : a.Perm b := by
  cases h with
  | mk u w i j _ _ _ => exact (List.Perm.swap j i w).append_left u

theorem flip_vec {a b : List Θ} (h : Flip S a b) : vec a = vec b :=
  funext fun i => (flip_perm h).count_eq i

theorem flip_isRun_left {a b : List Θ} (h : Flip S a b) : IsRun S a := by
  cases h with
  | mk _ _ _ _ _ h1 _ => exact h1

theorem flip_isRun_right {a b : List Θ} (h : Flip S a b) : IsRun S b := by
  cases h with
  | mk _ _ _ _ _ _ h2 => exact h2

theorem flip_append {a b l : List Θ} (h : Flip S a b) (h1 : IsRun S (a ++ l))
    (h2 : IsRun S (b ++ l)) : Flip S (a ++ l) (b ++ l) := by
  cases h with
  | mk u w i j hij _ _ =>
    have := Flip.mk (S := S) u (w ++ l) i j hij (by simpa using h1) (by simpa using h2)
    simpa using this

theorem flips_symm {a b : List Θ} (h : Flips S a b) : Flips S b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hf ih => exact ReflTransGen.head (flip_symm hf) ih

theorem flips_vec {a b : List Θ} (h : Flips S a b) : vec a = vec b := by
  induction h with
  | refl => rfl
  | tail _ hf ih => exact ih.trans (flip_vec hf)

theorem flips_isRun {a b : List Θ} (hr : IsRun S a) (h : Flips S a b) : IsRun S b := by
  induction h with
  | refl => exact hr
  | tail _ hf _ => exact flip_isRun_right hf

/-- Cancelling a common right factor, one letter at a time. -/
theorem flips_cancel (cancel : RightCancel S) {a b : List Θ} (v : List Θ) :
    IsRun S (a ++ v) → IsRun S (b ++ v) → Flips S (a ++ v) (b ++ v) → Flips S a b := by
  induction v using List.reverseRecOn with
  | nil => intro _ _ hf; simpa using hf
  | append_singleton v i ih =>
    intro h1 h2 hf
    simp only [← List.append_assoc] at h1 h2 hf
    exact ih (isRun_of_prefix h1 (List.prefix_append _ _))
      (isRun_of_prefix h2 (List.prefix_append _ _)) (cancel _ _ i h1 h2 hf)

/-- If every duplicate-free word over `A` extends `a` to a run, two orders of a duplicate-free
word over `A` are joined by flips. -/
theorem flips_of_perm_cube {l₁ l₂ : List Θ} (hp : l₁.Perm l₂) :
    ∀ {a : List Θ} {A : Finset Θ}, (∀ w : List Θ, w.Nodup → (∀ x ∈ w, x ∈ A) → IsRun S (a ++ w)) →
      l₁.Nodup → (∀ x ∈ l₁, x ∈ A) → Flips S (a ++ l₁) (a ++ l₂) := by
  induction hp with
  | nil => intro _ _ _ _ _; exact ReflTransGen.refl
  | cons x _ ih =>
    intro a A H hn hA
    have hx := List.nodup_cons.mp hn
    have := ih (a := a ++ [x]) (A := A.erase x)
      (fun w hw hwA => by
        have hxw : x ∉ w := fun h => by simpa using hwA x h
        have := H (x :: w) (List.nodup_cons.mpr ⟨hxw, hw⟩) (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hA y (List.mem_cons_self ..)
          · exact Finset.mem_of_mem_erase (hwA y hy))
        simpa using this)
      hx.2 (fun y hy => Finset.mem_erase.mpr ⟨fun h => hx.1 (h ▸ hy), hA y (List.mem_cons_of_mem _ hy)⟩)
    simpa using this
  | swap x y l =>
    intro a A H hn hA
    have hyx : y ≠ x := by rintro rfl; simp at hn
    exact ReflTransGen.single (Flip.mk a l y x hyx (H _ hn hA)
      (H _ ((List.Perm.swap x y l).nodup_iff.mp hn)
        fun z hz => hA z ((List.Perm.swap x y l).mem_iff.mpr hz)))
  | trans h₁ _ ih₁ ih₂ =>
    intro a A H hn hA
    exact (ih₁ H hn hA).trans
      (ih₂ H (h₁.nodup_iff.mp hn) fun z hz => hA z (h₁.mem_iff.mpr hz))

/-! ## Cubes -/

theorem down_empty (t : Θ → ℕ) : down t ∅ = t := by
  funext i
  simp [down]

theorem vec_append_part {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i) {a w : List Θ}
    (ha : vec a = down t A) (hw : w.Nodup) (hwA : ∀ x ∈ w, x ∈ A) :
    vec (a ++ w) = down t (A \ w.toFinset) := by
  funext i
  have h := congrFun ha i
  simp only [vec, down, List.count_append] at h ⊢
  by_cases hi : i ∈ w
  · have h1 := List.count_eq_one_of_mem hw hi
    have hiA := hwA i hi
    have := hpos i hiA
    rw [if_pos hiA] at h
    rw [if_neg (by simp [hi])]
    omega
  · have h1 := List.count_eq_zero_of_not_mem hi
    by_cases hiA : i ∈ A
    · rw [if_pos hiA] at h
      rw [if_pos (by simp [hi, hiA])]
      omega
    · rw [if_neg hiA] at h
      rw [if_neg (by simp [hiA])]
      omega

theorem vec_append_full {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i) {a w : List Θ}
    (ha : vec a = down t A) (hw : w.Nodup) (hwA : w.toFinset = A) : vec (a ++ w) = t := by
  rw [vec_append_part hpos ha hw (fun x hx => by rw [← hwA]; exact List.mem_toFinset.mpr hx),
    hwA, Finset.sdiff_self, down_empty]

theorem vec_eq_down {t : Θ → ℕ} {A : Finset Θ} {u v : List Θ} (h : vec (u ++ v) = t)
    (hv : v.Nodup) (hvA : v.toFinset = A) : vec u = down t A := by
  funext i
  have h' := congrFun h i
  simp only [vec, down, List.count_append] at h' ⊢
  by_cases hi : i ∈ A
  · have hiv : i ∈ v := by rw [← hvA] at hi; exact List.mem_toFinset.mp hi
    rw [List.count_eq_one_of_mem hv hiv] at h'
    rw [if_pos hi]
    omega
  · have hiv : i ∉ v := fun h => hi (by rw [← hvA]; exact List.mem_toFinset.mpr h)
    rw [List.count_eq_zero_of_not_mem hiv] at h'
    rw [if_neg hi]
    omega

/-- A run to the foot of a legal cube followed by a duplicate-free word over the cube is a run. -/
theorem cube_isRun {t : Θ → ℕ} {A : Finset Θ} (hc : Cube S t A) {a w : List Θ} (ha : IsRun S a)
    (hat : vec a = down t A) (hw : w.Nodup) (hwA : ∀ x ∈ w, x ∈ A) : IsRun S (a ++ w) := by
  intro u hu
  rw [List.inits_append, List.mem_append] at hu
  rcases hu with hu | hu
  · exact ha u hu
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    have hl' : l <+: w := (List.mem_inits l w).mp (List.mem_of_mem_tail hl)
    show S.legal (vec (a ++ l))
    rw [vec_append_part hc.1 hat (hl'.sublist.nodup hw) fun x hx => hwA x (hl'.subset hx)]
    exact hc.2 _ Finset.sdiff_subset

/-- Two orders of a legal cube after a run to its foot are joined by flips. -/
theorem cube_flips {t : Θ → ℕ} {A : Finset Θ} (hc : Cube S t A) {a v₁ v₂ : List Θ}
    (ha : IsRun S a) (hat : vec a = down t A) (h₁ : v₁.Nodup) (h₂ : v₂.Nodup)
    (e₁ : v₁.toFinset = A) (e₂ : v₂.toFinset = A) : Flips S (a ++ v₁) (a ++ v₂) :=
  flips_of_perm_cube (List.perm_of_nodup_nodup_toFinset_eq h₁ h₂ (e₁.trans e₂.symm))
    (fun _ hw hwA => cube_isRun hc ha hat hw hwA) h₁
    fun x hx => by rw [← e₁]; exact List.mem_toFinset.mpr hx

/-! ## Classes -/

theorem perm_of_vec {r r' : List Θ} (h : vec r = vec r') : r.Perm r' :=
  List.perm_iff_count.mpr fun a => congrFun h a

theorem mk_eq_iff {t : Θ → ℕ} {a b : RunsTo S t} :
    (Quot.mk _ a : Class S t) = Quot.mk _ b ↔ Flips S a.1 b.1 := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel x y hxy => exact ReflTransGen.single hxy
    | refl => exact ReflTransGen.refl
    | symm x y _ ih => exact flips_symm ih
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨b, hb⟩ := b
    change Flips S a.1 b at h
    induction h with
    | refl => rfl
    | @tail c d _ hf ih =>
      have hc : IsRun S c ∧ vec c = t := ⟨flip_isRun_left hf, (flip_vec hf).trans hb.2⟩
      exact (ih hc).trans (Quot.sound (r := fun a b : RunsTo S t => Flip S a.1 b.1)
        (a := ⟨c, hc⟩) (b := ⟨d, hb⟩) hf)

instance finite_runsTo (t : Θ → ℕ) : Finite (RunsTo S t) := by
  by_cases h : Nonempty (RunsTo S t)
  · obtain ⟨r₀⟩ := h
    refine Finite.of_injective (β := {l // l ∈ r₀.1.permutations.toFinset})
      (fun r => ⟨r.1, List.mem_toFinset.mpr (List.mem_permutations.mpr
        (perm_of_vec (r.2.2.trans r₀.2.2.symm)))⟩) ?_
    intro a b hab
    exact Subtype.ext (congrArg (fun x : {l // l ∈ r₀.1.permutations.toFinset} => x.1) hab)
  · haveI := not_nonempty_iff.mp h
    infer_instance

instance finite_class (t : Θ → ℕ) : Finite (Class S t) :=
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

/-- A run to the foot of a legal cube with the cube appended. -/
noncomputable def upRun {t : Θ → ℕ} {A : Finset Θ} (hc : Cube S t A) (a : RunsTo S (down t A)) :
    RunsTo S t :=
  ⟨a.1 ++ A.toList,
    cube_isRun hc a.2.1 a.2.2 (Finset.nodup_toList A) fun _ => Finset.mem_toList.mp,
    vec_append_full hc.1 a.2.2 (Finset.nodup_toList A) (Finset.toList_toFinset A)⟩

/-- Appending a legal cube, on classes. -/
noncomputable def classUp {t : Θ → ℕ} {A : Finset Θ} (hc : Cube S t A) :
    Class S (down t A) → Class S t :=
  Quot.lift (fun a => Quot.mk _ (upRun hc a)) fun a b h =>
    Quot.sound (flip_append h (upRun hc a).2.1 (upRun hc b).2.1)

/-- Over a legal cube, `fiber` counts a fiber of `classUp`. -/
theorem fiber_eq_card {t : Θ → ℕ} {A : Finset Θ} (hc : Cube S t A) (a : RunsTo S t) :
    fiber S a.1 A = Nat.card {c : Class S (down t A) // classUp hc c = Quot.mk _ a} := by
  rcases a with ⟨r, hr, rfl⟩
  show fiber S r A = _
  unfold fiber
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
  constructor
  · rintro ⟨b, rfl, v, hv, hvA, hf⟩
    exact mk_eq_iff.mpr ((cube_flips hc b.2.1 b.2.2 (Finset.nodup_toList A) hv
      (Finset.toList_toFinset A) hvA).trans hf)
  · intro h
    induction c using Quot.ind with
    | mk b =>
      exact ⟨b, rfl, A.toList, Finset.nodup_toList A, Finset.toList_toFinset A, mk_eq_iff.mp h⟩

/-- Summed over the classes at `t`, the fibers of a legal cube count the classes at its foot. -/
theorem sum_fiber {t : Θ → ℕ} {A : Finset Θ} [Fintype (Class S t)] (hc : Cube S t A) :
    ∑ c : Class S t, fiber S (Quot.out c).1 A = classes S (down t A) := by
  have e : ∀ c : Class S t, fiber S (Quot.out c).1 A = Nat.card {x // classUp hc x = c} := by
    intro c
    rw [fiber_eq_card hc (Quot.out c), Quot.out_eq]
  rw [Finset.sum_congr rfl fun c _ => e c, ← Nat.card_sigma, classes]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (classUp hc))

/-- With right cancellation, appending a legal cube is injective on classes. -/
theorem classUp_injective (cancel : RightCancel S) {t : Θ → ℕ} {A : Finset Θ}
    (hc : Cube S t A) : Function.Injective (classUp hc) := by
  intro x y hxy
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      exact mk_eq_iff.mpr (flips_cancel cancel A.toList (upRun hc a).2.1 (upRun hc b).2.1
        (mk_eq_iff.mp hxy))

theorem endsWith_empty {r : List Θ} (hr : IsRun S r) : EndsWith S r ∅ :=
  ⟨⟨fun i hi => absurd hi (Finset.notMem_empty i), fun B hB => by
      rw [Finset.subset_empty.mp hB, down_empty]; exact isRun_legal hr⟩,
    r, [], List.nodup_nil, List.toFinset_nil, by rw [List.append_nil]⟩

/-- Ending cubes are closed under subsets. -/
theorem endsWith_mono {r : List Θ} {A B : Finset Θ} (hr : IsRun S r) (hA : EndsWith S r A)
    (hB : B ⊆ A) : EndsWith S r B := by
  obtain ⟨hc, u, v, hv, hvA, hf⟩ := hA
  refine ⟨⟨fun i hi => hc.1 i (hB hi), fun C hC => hc.2 C (hC.trans hB)⟩,
    u ++ v.filter (fun x => !decide (x ∈ B)), v.filter (fun x => decide (x ∈ B)), hv.filter _,
    ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := hB h
    rw [← hvA] at this
    exact List.mem_toFinset.mp this
  · have huv := flips_isRun hr hf
    have hu := isRun_of_prefix huv (List.prefix_append u v)
    have hvec : vec u = down (vec r) A := vec_eq_down (flips_vec hf).symm hv hvA
    have hp : v.Perm (v.filter (fun x => !decide (x ∈ B)) ++ v.filter (fun x => decide (x ∈ B))) :=
      (List.perm_append_comm.trans (List.filter_append_perm _ v)).symm
    rw [List.append_assoc]
    exact hf.trans (flips_of_perm_cube hp (fun _ hw hwA => cube_isRun hc hu hvec hw hwA) hv
      fun x hx => by rw [← hvA]; exact List.mem_toFinset.mpr hx)

open Classical in
/-- With right cancellation, the fiber of a legal cube is one if the class ends with it, else
zero. -/
theorem fiber_cone (cancel : RightCancel S) {r : List Θ} {A : Finset Θ} (hr : IsRun S r)
    (hc : Cube S (vec r) A) : fiber S r A = if EndsWith S r A then 1 else 0 := by
  have e : fiber S r A = Nat.card {c : Class S (down (vec r) A) //
      classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))} :=
    fiber_eq_card hc ⟨r, hr, rfl⟩
  rw [e]
  haveI : Subsingleton {c : Class S (down (vec r) A) //
      classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))} :=
    ⟨fun x y => Subtype.ext (classUp_injective cancel hc (x.2.trans y.2.symm))⟩
  split_ifs with hE
  · obtain ⟨-, u, v, hv, hvA, hf⟩ := hE
    have huv := flips_isRun hr hf
    have hu := isRun_of_prefix huv (List.prefix_append u v)
    have hvec : vec u = down (vec r) A := vec_eq_down (flips_vec hf).symm hv hvA
    haveI : Nonempty {c : Class S (down (vec r) A) //
        classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))} :=
      ⟨⟨Quot.mk _ ⟨u, hu, hvec⟩, mk_eq_iff.mpr ((cube_flips hc hu hvec (Finset.nodup_toList A) hv
        (Finset.toList_toFinset A) hvA).trans (flips_symm hf))⟩⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  · haveI : IsEmpty {c : Class S (down (vec r) A) //
        classUp hc c = Quot.mk _ (⟨r, hr, rfl⟩ : RunsTo S (vec r))} := ⟨fun ⟨c, hc'⟩ => by
      induction c using Quot.ind with
      | mk b =>
        exact hE ⟨hc, b.1, A.toList, Finset.nodup_toList A, Finset.toList_toFinset A,
          flips_symm (mk_eq_iff.mp hc')⟩⟩
    exact Nat.card_of_isEmpty

/-! ## The two hypotheses -/

variable (S)

open Classical in
/-- The local form gives the count. -/
theorem I2_of_I2Local [Fintype Θ] (h : I2Local S) : I2 S := by
  intro t ht
  letI : Fintype (Class S t) := Fintype.ofFinite _
  have hne : ∀ c : Class S t, (Quot.out c).1 ≠ [] := by
    intro c h0
    apply ht
    rw [← (Quot.out c).2.2, h0]
    funext i
    simp [vec]
  have key : ∀ c : Class S t,
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S t A),
        (-1 : ℤ) ^ (A.card + 1) * (fiber S (Quot.out c).1 A : ℤ) = 1 := by
    intro c
    have := h (Quot.out c).1 (Quot.out c).2.1 (hne c)
    rwa [(Quot.out c).2.2] at this
  calc (classes S t : ℤ) = ∑ _c : Class S t, (1 : ℤ) := by
        simp [classes, Nat.card_eq_fintype_card]
    _ = ∑ c : Class S t,
          ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S t A),
            (-1 : ℤ) ^ (A.card + 1) * (fiber S (Quot.out c).1 A : ℤ) :=
        Finset.sum_congr rfl fun c _ => (key c).symm
    _ = ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S t A),
          ∑ c : Class S t, (-1 : ℤ) ^ (A.card + 1) * (fiber S (Quot.out c).1 A : ℤ) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← Finset.mul_sum, ← Nat.cast_sum, sum_fiber (Finset.mem_filter.mp hA).2.2]

open Classical in
/-- A cone with cancellation has Euler characteristic one. -/
theorem I2Local_of_cone [Fintype Θ] (cone : Cone S) (cancel : RightCancel S) :
    I2Local S := by
  intro r hr hne
  obtain ⟨i, hi⟩ := cone r hr hne
  set K := (Finset.univ : Finset (Finset Θ)).filter (EndsWith S r) with hK
  have h0 : ∅ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, endsWith_empty hr⟩
  have hsum : ∑ A ∈ K, (-1 : ℤ) ^ A.card = 0 := by
    refine Finset.sum_involution (fun A _ => if i ∈ A then A.erase i else insert i A)
      ?_ ?_ ?_ ?_
    · intro A _
      split_ifs with hA
      · obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 :=
          ⟨A.card - 1, by have := Finset.card_pos.mpr ⟨i, hA⟩; omega⟩
        rw [Finset.card_erase_of_mem hA, hm, Nat.add_sub_cancel, pow_succ]
        ring
      · rw [Finset.card_insert_of_notMem hA, pow_succ]
        ring
    · intro A _ _
      split_ifs with hA
      · intro h
        rw [← h] at hA
        simp at hA
      · intro h
        apply hA
        rw [← h]
        exact Finset.mem_insert_self i A
    · intro A hA
      have hE := (Finset.mem_filter.mp hA).2
      split_ifs with hiA
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, endsWith_mono hr hE (Finset.erase_subset i A)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi A hE⟩
    · intro A _
      by_cases hA : i ∈ A
      · simp [hA]
      · simp [hA, Finset.erase_insert hA]
  have e1 : ∀ A ∈ (Finset.univ : Finset (Finset Θ)).filter (fun A => A.Nonempty ∧ Cube S (vec r) A),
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

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.isRun_of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_of_prefix

/-- info: 'Minerva.Process.Cubes.isRun_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_legal

/-- info: 'Minerva.Process.Cubes.flip_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_symm

/-- info: 'Minerva.Process.Cubes.flip_perm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_perm

/-- info: 'Minerva.Process.Cubes.flip_vec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_vec

/-- info: 'Minerva.Process.Cubes.flip_isRun_left' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_isRun_left

/-- info: 'Minerva.Process.Cubes.flip_isRun_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_isRun_right

/-- info: 'Minerva.Process.Cubes.flip_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_append

/-- info: 'Minerva.Process.Cubes.flips_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_symm

/-- info: 'Minerva.Process.Cubes.flips_vec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_vec

/-- info: 'Minerva.Process.Cubes.flips_isRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_isRun

/-- info: 'Minerva.Process.Cubes.flips_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_cancel

/-- info: 'Minerva.Process.Cubes.flips_of_perm_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_of_perm_cube

/-- info: 'Minerva.Process.Cubes.down_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.down_empty

/-- info: 'Minerva.Process.Cubes.vec_append_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_append_part

/-- info: 'Minerva.Process.Cubes.vec_append_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_append_full

/-- info: 'Minerva.Process.Cubes.vec_eq_down' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_eq_down

/-- info: 'Minerva.Process.Cubes.cube_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cube_isRun

/-- info: 'Minerva.Process.Cubes.cube_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cube_flips

/-- info: 'Minerva.Process.Cubes.perm_of_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.perm_of_vec

/-- info: 'Minerva.Process.Cubes.mk_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.mk_eq_iff

/-- info: 'Minerva.Process.Cubes.finite_runsTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.finite_runsTo

/-- info: 'Minerva.Process.Cubes.finite_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.finite_class

/-- info: 'Minerva.Process.Cubes.fiber_eq_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fiber_eq_card

/-- info: 'Minerva.Process.Cubes.sum_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sum_fiber

/-- info: 'Minerva.Process.Cubes.classUp_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.classUp_injective

/-- info: 'Minerva.Process.Cubes.endsWith_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_empty

/-- info: 'Minerva.Process.Cubes.endsWith_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.endsWith_mono

/-- info: 'Minerva.Process.Cubes.fiber_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fiber_cone

/-- info: 'Minerva.Process.Cubes.I2_of_I2Local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_I2Local

/-- info: 'Minerva.Process.Cubes.I2Local_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2Local_of_cone
