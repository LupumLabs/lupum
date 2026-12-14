import Minerva.Process.Cubes.FirstStep
import Minerva.Process.Cubes.Count

/-! # Vector systems: cancellation and start squares give the count at the source

`J2_of_start_three`: with three threads and the top-filling axiom (`CubeAxiom`), if a first step
cancels (`LeftCancel`) and two first steps start a square (`StartsSquare`) at every shift, the
classes satisfy the count recursion over the legal cubes at the source (`J2`). Cancellation and
start squares are hypotheses here; `FirstStep` proves them.

The reduction (any thread type). A legal start cube `A` at the source, with `t` positive on `A`,
maps the classes at `down t A` seen from `up 0 A` to the classes at `t`, by putting an order of
`A` in front (`startUp`). With left cancellation at every shift the map is injective
(`startUp_injective`), and its image is the set of classes that begin with `A` (`BeginsWith`).
So `J2` follows from the class by class statement: the nonempty legal start cubes that begin a
class have alternating sum one (`J2_of_local`).

Three threads. Let `V` be the first letters of the class and `L a b` the legality of `e a + e b`.
The start cubes that begin the class are the letters of `V`, the pairs of `V` with `L`
(`StartsSquare` at the origin), and the triangle when all three pairs are legal (the top-filling
axiom at the origin, then `LeftCancel` and `StartsSquare` seen from a first letter). A flip path
leaves a first letter only through a legal pair (`first_change`), so no letter of `V` is isolated
unless `V` is a single letter. On three letters this forces Euler characteristic one
(`euler_three`). -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ] {S : VSys Θ}

/-! ## Shifts and cancellation of a prefix -/

omit [DecidableEq Θ] in
theorem shift_zero_self : S.shift 0 = S := by
  cases S
  simp [VSys.shift]

/-- Left cancellation at every shift cancels a common prefix, one letter at a time. -/
theorem flips_cancel_prefix (cancel : ∀ x, LeftCancel (S.shift x)) :
    ∀ (z : List Θ) (x : Θ → ℕ) {u v : List Θ}, Flips (S.shift x) (z ++ u) (z ++ v) →
      Flips (S.shift (x + vec z)) u v
  | [], x, u, v, hf => by simpa [vec_nil] using hf
  | a :: z, x, u, v, hf => by
    have h1 := cancel x a (z ++ u) (z ++ v) hf
    rw [shift_shift] at h1
    have h2 := flips_cancel_prefix cancel z (x + vec [a]) h1
    rwa [vec_cons a z, ← add_assoc]

/-! ## Start cubes -/

theorem vec_eq_up_zero {l : List Θ} (hl : l.Nodup) : vec l = up 0 l.toFinset := by
  have := up_eq_vec (u := []) hl rfl
  rw [vec_nil, List.nil_append] at this
  exact this.symm

/-- A duplicate-free word over a legal start cube is a run. -/
theorem isRun_of_startCube {A : Finset Θ} (hc : StartCube S A) {l : List Θ} (hl : l.Nodup)
    (hlA : ∀ x ∈ l, x ∈ A) : IsRun S l := by
  intro u hu
  have hp : u <+: l := (List.mem_inits u l).mp hu
  rw [vec_eq_up_zero (hp.sublist.nodup hl)]
  exact hc _ fun x hx => hlA x (hp.subset (List.mem_toFinset.mp hx))

/-- Two orders of a legal start cube in front of a run are joined by flips. -/
theorem startCube_perm_flips {A : Finset Θ} (hc : StartCube S A) {l₁ l₂ y : List Θ}
    (hp : l₁.Perm l₂) (hn : l₁.Nodup) (hA : ∀ x ∈ l₁, x ∈ A) (hr : IsRun S (l₁ ++ y)) :
    Flips S (l₁ ++ y) (l₂ ++ y) := by
  have h := flips_of_perm_cube (a := []) (A := A) hp
    (fun w hw hwA => by simpa using isRun_of_startCube hc hw hwA) hn hA
  exact flips_append_right (by simpa using h) hr

theorem up_add_down {t : Θ → ℕ} {A : Finset Θ} (hpos : ∀ i ∈ A, 0 < t i) :
    up 0 A + down t A = t := by
  funext i
  simp only [up, down, Pi.add_apply, Pi.zero_apply]
  split_ifs with hi
  · have := hpos i hi
    omega
  · omega

theorem eq_down_of_up_add {t w : Θ → ℕ} {A : Finset Θ} (h : up 0 A + w = t) : w = down t A := by
  funext i
  have := congrFun h i
  simp only [up, down, Pi.add_apply, Pi.zero_apply] at this ⊢
  split_ifs at this ⊢ <;> omega

theorem isRun_toList {A : Finset Θ} (hc : StartCube S A) : IsRun S A.toList :=
  isRun_of_startCube hc (Finset.nodup_toList A) fun _ => Finset.mem_toList.mp

theorem vec_toList (A : Finset Θ) : vec A.toList = up 0 A := by
  rw [vec_eq_up_zero (Finset.nodup_toList A), Finset.toList_toFinset]

/-- A run seen from the top of a legal start cube, with the cube in front. -/
noncomputable def startRun {t : Θ → ℕ} {A : Finset Θ} (hc : StartCube S A)
    (hpos : ∀ i ∈ A, 0 < t i) (y : RunsTo (S.shift (up 0 A)) (down t A)) : RunsTo S t :=
  ⟨A.toList ++ y.1, isRun_append_iff.mpr ⟨isRun_toList hc, by rw [vec_toList]; exact y.2.1⟩,
    by rw [vec_append, vec_toList, y.2.2]; exact up_add_down hpos⟩

/-- Putting a legal start cube in front, on classes. -/
noncomputable def startUp {t : Θ → ℕ} {A : Finset Θ} (hc : StartCube S A)
    (hpos : ∀ i ∈ A, 0 < t i) : Class (S.shift (up 0 A)) (down t A) → Class S t :=
  Quot.lift (fun y => Quot.mk _ (startRun hc hpos y)) fun a b h =>
    Quot.sound (flip_append_left (isRun_toList hc) (by simpa only [vec_toList] using h))

/-- With left cancellation at every shift, putting a legal start cube in front is injective. -/
theorem startUp_injective (cancel : ∀ x, LeftCancel (S.shift x)) {t : Θ → ℕ} {A : Finset Θ}
    (hc : StartCube S A) (hpos : ∀ i ∈ A, 0 < t i) : Function.Injective (startUp hc hpos) := by
  intro x y hxy
  induction x using Quot.ind with
  | mk a =>
    induction y using Quot.ind with
    | mk b =>
      have h1 : Flips S (A.toList ++ a.1) (A.toList ++ b.1) := mk_eq_iff.mp hxy
      have h2 := flips_cancel_prefix cancel A.toList 0 (u := a.1) (v := b.1)
        (by rw [shift_zero_self]; exact h1)
      rw [zero_add, vec_toList] at h2
      exact mk_eq_iff.mpr h2

/-- The class of `r` begins with the cube `A`: some run of it is an order of `A` followed by a
word. -/
def BeginsWith (S : VSys Θ) (r : List Θ) (A : Finset Θ) : Prop :=
  ∃ l y : List Θ, l.Nodup ∧ l.toFinset = A ∧ Flips S r (l ++ y)

theorem beginsWith_pos {r : List Θ} {A : Finset Θ} (h : BeginsWith S r A) :
    ∀ i ∈ A, 0 < vec r i := by
  obtain ⟨l, y, -, hlA, hf⟩ := h
  intro i hi
  have hil : i ∈ l := by rw [← hlA] at hi; exact List.mem_toFinset.mp hi
  rw [flips_vec hf]
  simp only [vec, List.count_append]
  have := List.count_pos_iff.mpr hil
  omega

theorem beginsWith_startUp {t : Θ → ℕ} {A : Finset Θ} (hc : StartCube S A)
    (hpos : ∀ i ∈ A, 0 < t i) (c : Class (S.shift (up 0 A)) (down t A)) :
    BeginsWith S (Quot.out (startUp hc hpos c)).1 A := by
  induction c using Quot.ind with
  | mk y =>
    exact ⟨A.toList, y.1, Finset.nodup_toList A, Finset.toList_toFinset A,
      mk_eq_iff.mp (Quot.out_eq (Quot.mk _ (startRun hc hpos y)))⟩

theorem startUp_surj {t : Θ → ℕ} {A : Finset Θ} (hc : StartCube S A)
    (hpos : ∀ i ∈ A, 0 < t i) (κ : Class S t) (hκ : BeginsWith S (Quot.out κ).1 A) :
    ∃ c, startUp hc hpos c = κ := by
  obtain ⟨l, y, hl, hlA, hf⟩ := hκ
  have hrun : IsRun S (l ++ y) := flips_isRun (Quot.out κ).2.1 hf
  have hvl : vec l = up 0 A := by rw [vec_eq_up_zero hl, hlA]
  have hy : IsRun (S.shift (up 0 A)) y := by rw [← hvl]; exact (isRun_append_iff.mp hrun).2
  have hvy : vec y = down t A := eq_down_of_up_add (by
    rw [← hvl, ← vec_append, ← flips_vec hf]; exact (Quot.out κ).2.2)
  refine ⟨Quot.mk _ ⟨y, hy, hvy⟩, ?_⟩
  rw [← Quot.out_eq κ]
  apply mk_eq_iff.mpr
  have hp : A.toList.Perm l := List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList A) hl
    (by rw [Finset.toList_toFinset, hlA])
  exact (startCube_perm_flips hc hp (Finset.nodup_toList A) (fun _ => Finset.mem_toList.mp)
    (startRun hc hpos ⟨y, hy, hvy⟩).2.1).trans (flips_symm hf)

open Classical in
/-- The classes at `t` that begin with a legal start cube count the classes at its top. -/
theorem sum_beginsWith (cancel : ∀ x, LeftCancel (S.shift x)) {t : Θ → ℕ} {A : Finset Θ}
    [Fintype (Class S t)] (hc : StartCube S A) (hpos : ∀ i ∈ A, 0 < t i) :
    (∑ κ : Class S t, if BeginsWith S (Quot.out κ).1 A then (1 : ℤ) else 0) =
      classes (S.shift (up 0 A)) (down t A) := by
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, classes]
  congr 1
  symm
  exact Nat.card_congr (Equiv.ofBijective
    (fun c => ⟨startUp hc hpos c, beginsWith_startUp hc hpos c⟩)
    ⟨fun x y hxy => startUp_injective cancel hc hpos (congrArg Subtype.val hxy),
      fun ⟨κ, hκ⟩ => by
        obtain ⟨c, hc'⟩ := startUp_surj hc hpos κ hκ
        exact ⟨c, Subtype.ext hc'⟩⟩)

open Classical in
/-- The source recursion from its class by class form. -/
theorem J2_of_local [Fintype Θ] (cancel : ∀ x, LeftCancel (S.shift x))
    (loc : ∀ r : List Θ, IsRun S r → r ≠ [] →
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
          (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < vec r i),
        (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S r A then 1 else 0) = 1) : J2 S := by
  intro t ht
  letI : Fintype (Class S t) := Fintype.ofFinite _
  have hne : ∀ c : Class S t, (Quot.out c).1 ≠ [] := by
    intro c h0
    apply ht
    rw [← (Quot.out c).2.2, h0]
    funext i
    simp [vec]
  have key : ∀ c : Class S t,
      ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
          (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < t i),
        (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S (Quot.out c).1 A then 1 else 0) = 1 := by
    intro c
    have := loc (Quot.out c).1 (Quot.out c).2.1 (hne c)
    rwa [(Quot.out c).2.2] at this
  calc (classes S t : ℤ) = ∑ _c : Class S t, (1 : ℤ) := by
        simp [classes, Nat.card_eq_fintype_card]
    _ = ∑ c : Class S t,
          ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
              (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < t i),
            (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S (Quot.out c).1 A then 1 else 0) :=
        Finset.sum_congr rfl fun c _ => (key c).symm
    _ = ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
              (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < t i),
          ∑ c : Class S t,
            (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S (Quot.out c).1 A then 1 else 0) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hA' := (Finset.mem_filter.mp hA).2
        rw [← Finset.mul_sum, sum_beginsWith cancel hA'.2.1 hA'.2.2]

open Classical in
/-- In the class by class form, the cubes counted are the legal start cubes that begin the class. -/
theorem local_sum_eq [Fintype Θ] (r : List Θ) :
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
        (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < vec r i),
      (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S r A then 1 else 0) =
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter
        (fun A => A.Nonempty ∧ (StartCube S A ∧ BeginsWith S r A)),
      (-1 : ℤ) ^ (A.card + 1) := by
  have e1 : ∀ A ∈ (Finset.univ : Finset (Finset Θ)).filter
      (fun A => A.Nonempty ∧ StartCube S A ∧ ∀ i ∈ A, 0 < vec r i),
      (-1 : ℤ) ^ (A.card + 1) * (if BeginsWith S r A then 1 else 0) =
        if BeginsWith S r A then (-1 : ℤ) ^ (A.card + 1) else 0 := by
    intro A _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2, beginsWith_pos h3⟩, h3⟩

/-! ## The start cubes that begin a class -/

section Finsets

variable {a b c : Θ}

theorem up_zero_pair (hab : a ≠ b) : up 0 {a, b} = vec [a, b] :=
  up_zero_eq_vec (by simp [hab]) (by simp)

theorem erase_pair_left (hab : a ≠ b) : ({a, b} : Finset Θ).erase a = {b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem erase_pair_right (hab : a ≠ b) : ({a, b} : Finset Θ).erase b = {a} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem erase_triple_a (hab : a ≠ b) (hac : a ≠ c) : ({a, b, c} : Finset Θ).erase a = {b, c} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem erase_triple_b (hab : a ≠ b) (hbc : b ≠ c) : ({a, b, c} : Finset Θ).erase b = {a, c} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem erase_triple_c (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset Θ).erase c = {a, b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem pair_subset_triple_ab (a b c : Θ) : ({a, b} : Finset Θ) ⊆ {a, b, c} := by
  intro x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_subset_triple_ac (a b c : Θ) : ({a, c} : Finset Θ) ⊆ {a, b, c} := by
  intro x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem pair_subset_triple_bc (a b c : Θ) : ({b, c} : Finset Θ) ⊆ {a, b, c} := by
  intro x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

end Finsets

section Begin

variable {r : List Θ}

theorem legal_up_empty (hr : IsRun S r) : S.legal (up 0 ∅) := by
  rw [up_zero_eq_vec List.nodup_nil List.toFinset_nil]
  exact hr [] (by simp)

/-- A start cube is legal if its top is legal and each facet is a legal start cube. -/
theorem startCube_of_erase {A : Finset Θ} (h : S.legal (up 0 A))
    (hf : ∀ x ∈ A, StartCube S (A.erase x)) : StartCube S A := by
  intro B hB
  by_cases hBA : B = A
  · rw [hBA]
    exact h
  · obtain ⟨x, hxA, hxB⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hB, hBA⟩)
    exact hf x hxA B fun y hy => Finset.mem_erase.mpr ⟨fun e => hxB (e ▸ hy), hB hy⟩

theorem legal_single_of_first (hr : IsRun S r) {a : Θ} (ha : ∃ y, Flips S r (a :: y)) :
    S.legal (vec [a]) := by
  obtain ⟨y, hy⟩ := ha
  exact isRun_legal (isRun_of_prefix (flips_isRun hr hy) (by simp))

theorem startCube_single (hr : IsRun S r) {a : Θ} (ha : ∃ y, Flips S r (a :: y)) :
    StartCube S {a} := by
  refine startCube_of_erase ?_ fun x hx => ?_
  · rw [up_zero_eq_vec (List.nodup_singleton a) (by simp)]
    exact legal_single_of_first hr ha
  · rw [Finset.mem_singleton.mp hx, Finset.erase_singleton]
    intro B hB
    rw [Finset.subset_empty.mp hB]
    exact legal_up_empty hr

theorem beginsWith_single_iff {a : Θ} : BeginsWith S r {a} ↔ ∃ y, Flips S r (a :: y) := by
  constructor
  · rintro ⟨l, y, hl, hlA, hf⟩
    rw [eq_singleton_of_toFinset hl hlA] at hf
    exact ⟨y, hf⟩
  · rintro ⟨y, hy⟩
    exact ⟨[a], y, List.nodup_singleton a, by simp, hy⟩

/-- The cubes that begin a class, inside a legal start cube, are closed under subsets. -/
theorem beginsWith_mono (hr : IsRun S r) {A B : Finset Θ} (hc : StartCube S A)
    (hA : BeginsWith S r A) (hB : B ⊆ A) : BeginsWith S r B := by
  obtain ⟨l, y, hl, hlA, hf⟩ := hA
  have hp : l.Perm (l.filter (fun x => decide (x ∈ B)) ++ l.filter (fun x => !decide (x ∈ B))) :=
    (List.filter_append_perm _ l).symm
  have hfl := startCube_perm_flips (y := y) hc hp hl
    (fun x hx => by rw [← hlA]; exact List.mem_toFinset.mpr hx) (flips_isRun hr hf)
  refine ⟨l.filter (fun x => decide (x ∈ B)), l.filter (fun x => !decide (x ∈ B)) ++ y,
    hl.filter _, ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have := hB h
    rw [← hlA] at this
    exact List.mem_toFinset.mp this
  · rw [← List.append_assoc]
    exact hf.trans hfl

theorem begins_mono (hr : IsRun S r) {A B : Finset Θ} (h : StartCube S A ∧ BeginsWith S r A)
    (hB : B ⊆ A) : StartCube S B ∧ BeginsWith S r B :=
  ⟨fun C hC => h.1 C (hC.trans hB), beginsWith_mono hr h.1 h.2 hB⟩

theorem begins_single_iff (hr : IsRun S r) {a : Θ} :
    StartCube S {a} ∧ BeginsWith S r {a} ↔ ∃ y, Flips S r (a :: y) :=
  ⟨fun h => beginsWith_single_iff.mp h.2,
    fun h => ⟨startCube_single hr h, beginsWith_single_iff.mpr h⟩⟩

/-- Two first letters over a legal square begin the class in that order. -/
theorem first_square (sq : StartsSquare S) (hr : IsRun S r) {a b : Θ} (hab : a ≠ b)
    (ha : ∃ y, Flips S r (a :: y)) (hb : ∃ y, Flips S r (b :: y)) (hl : S.legal (vec [a, b])) :
    ∃ y, Flips S r (a :: b :: y) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨y, hy, -⟩ := sq a b u v hab ((flips_symm hu).trans hv) hl
  have ha1 : IsRun S [a] := isRun_of_prefix (flips_isRun hr hu) (by simp)
  exact ⟨y, hu.trans (flips_append_left (z := [a]) ha1 hy)⟩

theorem begins_pair_iff (sq : StartsSquare S) (hr : IsRun S r) {a b : Θ} (hab : a ≠ b) :
    StartCube S {a, b} ∧ BeginsWith S r {a, b} ↔
      (∃ y, Flips S r (a :: y)) ∧ (∃ y, Flips S r (b :: y)) ∧ S.legal (vec [a, b]) := by
  have hn : ([a, b] : List Θ).Nodup := by simp [hab]
  have e : up 0 {a, b} = vec [a, b] := up_zero_pair hab
  constructor
  · intro h
    refine ⟨(begins_single_iff hr).mp (begins_mono hr h (by simp)),
      (begins_single_iff hr).mp (begins_mono hr h (by simp)), ?_⟩
    rw [← e]
    exact h.1 _ subset_rfl
  · rintro ⟨ha, hb, hl⟩
    refine ⟨startCube_of_erase (by rw [e]; exact hl) fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [erase_pair_left hab]
        exact startCube_single hr hb
      · rw [Finset.mem_singleton.mp hx, erase_pair_right hab]
        exact startCube_single hr ha
    · obtain ⟨y, hy⟩ := first_square sq hr hab ha hb hl
      exact ⟨[a, b], y, hn, by simp, hy⟩

/-- Three first letters with legal pairs: the top-filling axiom makes the cube legal, and the
square seen from the first letter begins the class with all three. -/
theorem begins_triple_iff (h : CubeAxiom S) (canc : LeftCancel S) (sq : StartsSquare S)
    (sqa : ∀ a, StartsSquare (S.shift (vec [a]))) (hr : IsRun S r) {a b c : Θ}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    StartCube S {a, b, c} ∧ BeginsWith S r {a, b, c} ↔
      (∃ y, Flips S r (a :: y)) ∧ (∃ y, Flips S r (b :: y)) ∧ (∃ y, Flips S r (c :: y)) ∧
        S.legal (vec [a, b]) ∧ S.legal (vec [a, c]) ∧ S.legal (vec [b, c]) := by
  have hn : ([a, b, c] : List Θ).Nodup := by simp [hab, hbc, hac]
  have e : up 0 {a, b, c} = vec [a, b, c] := up_zero_eq_vec hn (by simp)
  constructor
  · intro H
    obtain ⟨ha, hb, lab⟩ :=
      (begins_pair_iff sq hr hab).mp (begins_mono hr H (pair_subset_triple_ab a b c))
    obtain ⟨-, hc, lac⟩ :=
      (begins_pair_iff sq hr hac).mp (begins_mono hr H (pair_subset_triple_ac a b c))
    obtain ⟨-, -, lbc⟩ :=
      (begins_pair_iff sq hr hbc).mp (begins_mono hr H (pair_subset_triple_bc a b c))
    exact ⟨ha, hb, hc, lab, lac, lbc⟩
  · rintro ⟨ha, hb, hc, lab, lac, lbc⟩
    have habc : S.legal (up 0 {a, b, c}) := h 0 a b c hab hbc hac
      (by rw [up_zero_pair hab]; exact lab) (by rw [up_zero_pair hac]; exact lac)
      (by rw [up_zero_pair hbc]; exact lbc)
    refine ⟨startCube_of_erase habc fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [erase_triple_a hab hac]
        exact ((begins_pair_iff sq hr hbc).mpr ⟨hb, hc, lbc⟩).1
      · rw [erase_triple_b hab hbc]
        exact ((begins_pair_iff sq hr hac).mpr ⟨ha, hc, lac⟩).1
      · rw [erase_triple_c hac hbc]
        exact ((begins_pair_iff sq hr hab).mpr ⟨ha, hb, lab⟩).1
    · obtain ⟨y1, h1⟩ := first_square sq hr hab ha hb lab
      obtain ⟨y2, h2⟩ := first_square sq hr hac ha hc lac
      have hf := canc a (b :: y1) (c :: y2) ((flips_symm h1).trans h2)
      have hl : (S.shift (vec [a])).legal (vec [b, c]) := by
        show S.legal (vec [a] + vec [b, c])
        rw [← vec_cons, ← e]
        exact habc
      obtain ⟨y, hy, -⟩ := sqa a b c y1 y2 hbc hf hl
      have hrun1 : IsRun S (a :: b :: y1) := flips_isRun hr h1
      have hb1 : IsRun (S.shift (vec [a])) [b] :=
        isRun_of_prefix (isRun_shift_of_cons hrun1) (by simp)
      have ha1 : IsRun S [a] := isRun_of_prefix hrun1 (by simp)
      have l2 := flips_append_left (z := [a]) ha1 (flips_append_left (z := [b]) hb1 hy)
      exact ⟨[a, b, c], y, hn, by simp, h1.trans l2⟩

/-- A flip path leaves its first letter through a flip of the first two steps. -/
theorem first_change {d : Θ} {u w : List Θ} (hf : Flips S (d :: u) w) :
    (∀ y, w ≠ d :: y) → ∃ e y, e ≠ d ∧ Flips S (d :: u) (d :: e :: y) ∧ IsRun S (e :: d :: y) := by
  induction hf with
  | refl => intro hw; exact absurd rfl (hw u)
  | @tail b c hab hbc ih =>
    intro hc
    by_cases hb : ∃ y, b = d :: y
    · obtain ⟨y0, hy0⟩ := hb
      cases hbc with
      | mk p w i j hij h1 h2 =>
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hy0
          obtain ⟨rfl, rfl⟩ := hy0
          exact ⟨j, w, Ne.symm hij, by simpa using hab, by simpa using h2⟩
        | cons x p =>
          simp only [List.cons_append, List.cons.injEq] at hy0
          exact absurd (by rw [hy0.1]; simp) (hc (p ++ j :: i :: w))
    · exact ih fun y e => hb ⟨y, e⟩

/-- Two first letters: the first one has a neighbour among the first letters over a legal
square. -/
theorem leave_first (hr : IsRun S r) {a b : Θ} (hab : a ≠ b) (ha : ∃ y, Flips S r (a :: y))
    (hb : ∃ y, Flips S r (b :: y)) :
    ∃ c, c ≠ a ∧ (∃ y, Flips S r (c :: y)) ∧ S.legal (vec [a, c]) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨e, y, hea, hf, he⟩ :=
    first_change ((flips_symm hu).trans hv) fun y h => hab (List.cons.inj h).1.symm
  have hrun : IsRun S (a :: e :: y) := flips_isRun hr (hu.trans hf)
  exact ⟨e, hea, ⟨a :: y, (hu.trans hf).tail (Flip.mk [] y a e (Ne.symm hea) hrun he)⟩,
    isRun_legal (isRun_of_prefix hrun (by simp))⟩

end Begin

/-! ## Euler characteristic one on three letters -/

/-- A complex on three letters: the letters of `V`, the pairs of `V` in `L`, the triangle when
all three pairs are in `L`. If no letter of `V` is isolated unless `V` is one letter, the
nonempty faces have alternating sum one. -/
theorem euler_three (P : Finset (Fin 3) → Prop) [DecidablePred P] (V : Fin 3 → Prop)
    (L : Fin 3 → Fin 3 → Prop) (hL : ∀ a b, L a b → L b a)
    (h1 : ∀ a, P {a} ↔ V a) (h2 : ∀ a b, a ≠ b → (P {a, b} ↔ V a ∧ V b ∧ L a b))
    (h3 : P {0, 1, 2} ↔ V 0 ∧ V 1 ∧ V 2 ∧ L 0 1 ∧ L 0 2 ∧ L 1 2) (hne : ∃ a, V a)
    (leave : ∀ a b, a ≠ b → V a → V b → ∃ c, c ≠ a ∧ V c ∧ L a c) :
    ∑ A ∈ (Finset.univ : Finset (Finset (Fin 3))).filter (fun A => A.Nonempty ∧ P A),
      (-1 : ℤ) ^ (A.card + 1) = 1 := by
  classical
  have o0 : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  have o1 : ∀ x : Fin 3, x ≠ 1 → x = 0 ∨ x = 2 := by decide
  have o2 : ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 := by decide
  have c0 : V 0 → V 1 ∨ V 2 → V 1 ∧ L 0 1 ∨ V 2 ∧ L 0 2 := by
    intro h0 h12
    obtain ⟨c, hc, hv, hl⟩ : ∃ c, c ≠ 0 ∧ V c ∧ L 0 c := by
      rcases h12 with h | h
      · exact leave 0 1 (by decide) h0 h
      · exact leave 0 2 (by decide) h0 h
    rcases o0 c hc with rfl | rfl
    · exact Or.inl ⟨hv, hl⟩
    · exact Or.inr ⟨hv, hl⟩
  have c1 : V 1 → V 0 ∨ V 2 → V 0 ∧ L 0 1 ∨ V 2 ∧ L 1 2 := by
    intro h0 h12
    obtain ⟨c, hc, hv, hl⟩ : ∃ c, c ≠ 1 ∧ V c ∧ L 1 c := by
      rcases h12 with h | h
      · exact leave 1 0 (by decide) h0 h
      · exact leave 1 2 (by decide) h0 h
    rcases o1 c hc with rfl | rfl
    · exact Or.inl ⟨hv, hL _ _ hl⟩
    · exact Or.inr ⟨hv, hl⟩
  have c2 : V 2 → V 0 ∨ V 1 → V 0 ∧ L 0 2 ∨ V 1 ∧ L 1 2 := by
    intro h0 h12
    obtain ⟨c, hc, hv, hl⟩ : ∃ c, c ≠ 2 ∧ V c ∧ L 2 c := by
      rcases h12 with h | h
      · exact leave 2 0 (by decide) h0 h
      · exact leave 2 1 (by decide) h0 h
    rcases o2 c hc with rfl | rfl
    · exact Or.inl ⟨hv, hL _ _ hl⟩
    · exact Or.inr ⟨hv, hL _ _ hl⟩
  have hne' : V 0 ∨ V 1 ∨ V 2 := by
    obtain ⟨a, ha⟩ := hne
    have : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases this a with rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr ha)
  have hu : (Finset.univ : Finset (Finset (Fin 3))) =
      {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have k01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have k02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have k12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have k012 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [Finset.sum_filter, hu]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [h1, h2 0 1 (by decide), h2 0 2 (by decide), h2 1 2 (by decide), h3, k01, k02, k12,
    k012, Finset.card_singleton, Finset.not_nonempty_empty, Finset.singleton_nonempty,
    Finset.insert_nonempty, true_and, false_and, if_false]
  by_cases a0 : V 0 <;> by_cases a1 : V 1 <;> by_cases a2 : V 2 <;> by_cases b01 : L 0 1 <;>
    by_cases b02 : L 0 2 <;> by_cases b12 : L 1 2 <;>
    simp [a0, a1, a2, b01, b02, b12] at c0 c1 c2 hne' ⊢

/-! ## Three threads -/

/-- Cancellation and start squares at every shift give the source recursion on three threads. -/
theorem J2_of_start_three (S : VSys (Fin 3)) (h : CubeAxiom S)
    (cancel : ∀ x, LeftCancel (S.shift x)) (square : ∀ x, StartsSquare (S.shift x)) : J2 S := by
  classical
  have sq : StartsSquare S := by simpa only [shift_zero_self] using square 0
  have canc : LeftCancel S := by simpa only [shift_zero_self] using cancel 0
  refine J2_of_local cancel fun r hr hne => ?_
  rw [local_sum_eq]
  refine euler_three _ (fun a => ∃ y, Flips S r (a :: y)) (fun a b => S.legal (vec [a, b]))
    (fun a b hl => legal_of_vec_eq hl (vec_perm (List.Perm.swap b a [])))
    (fun a => begins_single_iff hr) (fun a b hab => begins_pair_iff sq hr hab)
    (begins_triple_iff h canc sq (fun a => square (vec [a])) hr (by decide) (by decide)
      (by decide)) ?_ (fun a b hab ha hb => leave_first hr hab ha hb)
  obtain ⟨a, y, rfl⟩ : ∃ a y, r = a :: y := by
    cases r with
    | nil => exact absurd rfl hne
    | cons a y => exact ⟨a, y, rfl⟩
  exact ⟨a, y, ReflTransGen.refl⟩

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.shift_zero_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_zero_self

/-- info: 'Minerva.Process.Cubes.flips_cancel_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_cancel_prefix

/-- info: 'Minerva.Process.Cubes.vec_eq_up_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_eq_up_zero

/-- info: 'Minerva.Process.Cubes.isRun_of_startCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_of_startCube

/-- info: 'Minerva.Process.Cubes.startCube_perm_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startCube_perm_flips

/-- info: 'Minerva.Process.Cubes.up_add_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_add_down

/-- info: 'Minerva.Process.Cubes.eq_down_of_up_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.eq_down_of_up_add

/-- info: 'Minerva.Process.Cubes.isRun_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.isRun_toList

/-- info: 'Minerva.Process.Cubes.vec_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.vec_toList

/-- info: 'Minerva.Process.Cubes.startUp_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startUp_injective

/-- info: 'Minerva.Process.Cubes.beginsWith_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.beginsWith_pos

/-- info: 'Minerva.Process.Cubes.beginsWith_startUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.beginsWith_startUp

/-- info: 'Minerva.Process.Cubes.startUp_surj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startUp_surj

/-- info: 'Minerva.Process.Cubes.sum_beginsWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.sum_beginsWith

/-- info: 'Minerva.Process.Cubes.J2_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_local

/-- info: 'Minerva.Process.Cubes.local_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.local_sum_eq

/-- info: 'Minerva.Process.Cubes.up_zero_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_zero_pair

/-- info: 'Minerva.Process.Cubes.erase_pair_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.erase_pair_left

/-- info: 'Minerva.Process.Cubes.erase_pair_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.erase_pair_right

/-- info: 'Minerva.Process.Cubes.erase_triple_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.erase_triple_a

/-- info: 'Minerva.Process.Cubes.erase_triple_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.erase_triple_b

/-- info: 'Minerva.Process.Cubes.erase_triple_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.erase_triple_c

/-- info: 'Minerva.Process.Cubes.pair_subset_triple_ab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.pair_subset_triple_ab

/-- info: 'Minerva.Process.Cubes.pair_subset_triple_ac' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.pair_subset_triple_ac

/-- info: 'Minerva.Process.Cubes.pair_subset_triple_bc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.pair_subset_triple_bc

/-- info: 'Minerva.Process.Cubes.legal_up_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_up_empty

/-- info: 'Minerva.Process.Cubes.startCube_of_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startCube_of_erase

/-- info: 'Minerva.Process.Cubes.legal_single_of_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_single_of_first

/-- info: 'Minerva.Process.Cubes.startCube_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startCube_single

/-- info: 'Minerva.Process.Cubes.beginsWith_single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.beginsWith_single_iff

/-- info: 'Minerva.Process.Cubes.beginsWith_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.beginsWith_mono

/-- info: 'Minerva.Process.Cubes.begins_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.begins_mono

/-- info: 'Minerva.Process.Cubes.begins_single_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.begins_single_iff

/-- info: 'Minerva.Process.Cubes.first_square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.first_square

/-- info: 'Minerva.Process.Cubes.begins_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.begins_pair_iff

/-- info: 'Minerva.Process.Cubes.begins_triple_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.begins_triple_iff

/-- info: 'Minerva.Process.Cubes.first_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.first_change

/-- info: 'Minerva.Process.Cubes.leave_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.leave_first

/-- info: 'Minerva.Process.Cubes.euler_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.euler_three

/-- info: 'Minerva.Process.Cubes.J2_of_start_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_start_three
