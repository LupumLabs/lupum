import Minerva.Affect.Trajectory

/-!
# Row-local laws and their arity on a finite answer matrix

This module states the arity of row-local laws for an arbitrary finite matrix
`ev : T → X → Ans`. A column `t : T` is a candidate (a tree at the corner); a row `z : X` is a
legal input; `ev t z` is the answer. A family `c : X → Ans` is realizable when it is a column.
The module imports no corner object.

* `Real F c`: one column agrees with `c` on each row of the sample `F`. A law `ρ` reads a sample
  and a family. `Local ρ`: the law reads the family only on the sample. `Sound ρ`: each column
  passes on each sample. `Complete k ρ`: a family that passes on each sample of at most `k` rows
  is a column. `KWise k c`: `c` is realizable on each sample of at most `k` rows.
* `real_implies_law` (SL): a local and sound law accepts each realizable sample.
  `complete_iff_kwise` (MA): a local, sound law complete at `k` exists if and only if each
  `k`-wise realizable family is a column; `Real` is the law of the converse.
* `kwise_card_T` (FW): `|T|`-wise realizability gives a column. `arity`: the least such `k`
  (`Nat.find`). `arity_le_iff`, `arity_le_card_T`, `arity_le_card_X`.
* Cores. `IsCore Y c`: `Y` is not realizable and each deletion of one row is (an
  inclusion-minimal obstruction). `exists_core`: each unrealizable sample contains a core.
  `core_identity` (PW, identity-submatrix form): the deletion realizers `w y` differ from `c`
  at `y` only, so `w` is injective (`core_injective`) and `core_card_le_range`,
  `core_card_le` bound `|Y|`. `core_lower`: a local, sound law accepts `c` on each proper
  subsample of a core.
* Discrepancy sets. `D t c` is the set of rows where the column `t` differs from `c`.
  `not_real_iff_transversal`: a sample refutes `c` if and only if it meets each `D t c`. So the
  least refuting sample of `c` is a least transversal of the family `D c`.
  `core_minTransversal`: a core of `c` is a minimal transversal of the discrepancy family of each
  total family that agrees with `c` on the core. `minTransversal_core`: a minimal transversal
  of a total `c` is a core, and `c` is not realizable.
* `H`: the hereditary number, the largest core (`Nat.find` of the least bound on core sizes).
  `core_le_H`, `H_le_of_cores`, `H_attained`, `H_minTransversal` (H is the largest minimal
  transversal of the discrepancy family of a nonrealizable family), `H_le_range`,
  `H_le_card_T`, `H_le_card_X`, `arity_le_of_cores`, `arity_le_H`.
* Restriction (HI). `restrict ev Y`: the submatrix on the rows of `Y`.
  `arity_restrict_le_H`: each restriction has arity at most `H`. `arity_restrict_core`: on a core
  `Y` the arity of the restriction is `|Y|`. `H_eq_sup_restrict`: `H` is the largest arity of a
  restriction, and one restriction attains it.

The two quantities. The arity `a` of the domain is the least sample size at which a local, sound
law is complete. The hereditary number `H` is the largest arity over all row subdomains, which
equals the largest core. The chain is `a ≤ H ≤ min(|X|, |R_X|) ≤ |T|`, with `R_X` the set of
distinct columns (`arity_le_H`, `H_le_card_X`, `H_le_range`, `H_le_card_T`).

Sources. The arity is the consistency dimension of Balcázar, Castro, Guijarro and Simon (TCS 288
(2002), Section 2.1 and Theorem 5) and of Chase and Freitag (COLT 2020, Definitions 2.4 and
2.16). The hereditary number is the decomposability degree of Jeavons, Cohen and Cooper (AI 101
(1998), Definition 3.3): the least `k` such that each `k`-wise consistent partial labelling of
each row subset extends.

Row-compatible Helly convention. A sample with two labels at one row is an obstruction of size
two. Here a family `c : X → Ans` read on a `Finset` is already a partial function, so the case
does not occur and no lemma is needed.

Non-claims. The module states no bound for a specific matrix; the corner values are in
`Minerva.Affect.TrajectoryTwoPortArity`. The extremal-trace bound (`H ≤ 6` at the
corner) is not mechanized. The optional comparison with the teaching dimension (ET) is not
stated.
-/

namespace Minerva.Affect.TrajectoryRowLocal

variable {X T Ans : Type}

section Defs

variable [Fintype X] [DecidableEq X] [DecidableEq Ans] (ev : T → X → Ans)

/-- One column agrees with `c` on each row of the sample `F`. -/
def Real (F : Finset X) (c : X → Ans) : Prop := ∃ t, ∀ z ∈ F, ev t z = c z

/-- A law reads a sample and a family. -/
abbrev Law (X Ans : Type) : Type := Finset X → (X → Ans) → Prop

/-- The law reads the family only on the sample. -/
def Local (ρ : Law X Ans) : Prop := ∀ F c c', (∀ z ∈ F, c z = c' z) → (ρ F c ↔ ρ F c')

/-- Each column passes on each sample. -/
def Sound (ρ : Law X Ans) : Prop := ∀ t F, ρ F (ev t)

/-- A family that passes on each sample of at most `k` rows is a column. -/
def Complete (k : ℕ) (ρ : Law X Ans) : Prop :=
  ∀ c, (∀ F : Finset X, F.card ≤ k → ρ F c) → ∃ t, ev t = c

/-- The family is realizable on each sample of at most `k` rows. -/
def KWise (k : ℕ) (c : X → Ans) : Prop := ∀ F : Finset X, F.card ≤ k → Real ev F c

/-- An inclusion-minimal obstruction: `Y` is not realizable, and each deletion of one row is. -/
def IsCore (Y : Finset X) (c : X → Ans) : Prop := ¬ Real ev Y c ∧ ∀ y ∈ Y, Real ev (Y.erase y) c

/-- The discrepancy set of the column `t`: the rows where it differs from `c`. -/
def D (t : T) (c : X → Ans) : Finset X := Finset.univ.filter fun z => ev t z ≠ c z

/-- The sample meets each discrepancy set of `c`. -/
def Transversal (F : Finset X) (c : X → Ans) : Prop := ∀ t, ∃ z ∈ F, z ∈ D ev t c

/-- A transversal of the discrepancy family with no transversal after the deletion of one row. -/
def MinTransversal (F : Finset X) (c : X → Ans) : Prop :=
  Transversal ev F c ∧ ∀ y ∈ F, ¬ Transversal ev (F.erase y) c

/-- The submatrix on the rows of `Y`. -/
def restrict (Y : Finset X) : T → Y → Ans := fun t z => ev t z.1

end Defs

variable {ev : T → X → Ans}

/-! ## The law `Real` and the arity -/

/-- `Real` reads the family only on the sample. -/
theorem real_local : Local (Real ev) := by
  intro F c c' h
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun z hz => (ht z hz).trans (h z hz)⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, fun z hz => (ht z hz).trans (h z hz).symm⟩

/-- Each column is realizable on each sample. -/
theorem real_sound : Sound ev (Real ev) := fun t _ => ⟨t, fun _ _ => rfl⟩

/-- Realizability passes to subsamples. -/
theorem real_mono {F G : Finset X} {c : X → Ans} (hs : F ⊆ G) (h : Real ev G c) : Real ev F c :=
  let ⟨t, ht⟩ := h
  ⟨t, fun z hz => ht z (hs hz)⟩

/-- SL: a local and sound law accepts each realizable sample. -/
theorem real_implies_law {ρ : Law X Ans} (hl : Local ρ) (hs : Sound ev ρ) {F : Finset X}
    {c : X → Ans} (h : Real ev F c) : ρ F c := by
  obtain ⟨t, ht⟩ := h
  exact (hl F (ev t) c ht).mp (hs t F)

/-- MA: a local, sound law complete at `k` exists if and only if each `k`-wise realizable family
is a column. -/
theorem complete_iff_kwise (k : ℕ) :
    (∃ ρ, Local ρ ∧ Sound ev ρ ∧ Complete ev k ρ) ↔ ∀ c, KWise ev k c → ∃ t, ev t = c := by
  constructor
  · rintro ⟨ρ, hl, hs, hc⟩ c hk
    exact hc c fun F hF => real_implies_law hl hs (hk F hF)
  · intro h
    exact ⟨Real ev, real_local, real_sound, h⟩

/-- `k`-wise realizability passes to smaller bounds. -/
theorem kwise_mono {j k : ℕ} (hjk : j ≤ k) {c : X → Ans} (h : KWise ev k c) : KWise ev j c :=
  fun F hF => h F (hF.trans hjk)

variable [Fintype X] in
/-- Realizability on all rows is realizability. -/
theorem real_univ_iff {c : X → Ans} : Real ev Finset.univ c ↔ ∃ t, ev t = c :=
  ⟨fun ⟨t, ht⟩ => ⟨t, funext fun z => ht z (Finset.mem_univ z)⟩,
    fun ⟨t, ht⟩ => ⟨t, fun z _ => by rw [ht]⟩⟩

section Arity

variable [Fintype T] [DecidableEq X]

/-- FW: `|T|`-wise realizability gives a column. Each other column differs from `c` at a chosen
row; the chosen rows form a sample of at most `|T|` rows. -/
theorem kwise_card_T {c : X → Ans} (h : KWise ev (Fintype.card T) c) : ∃ t, ev t = c := by
  refine Classical.byContradiction fun hn => ?_
  have hd : ∀ t, ∃ z, ev t z ≠ c z := fun t =>
    Classical.byContradiction fun hz => hn ⟨t, funext fun z =>
      Classical.byContradiction fun e => hz ⟨z, e⟩⟩
  choose w hw using hd
  obtain ⟨t, ht⟩ := h (Finset.univ.image w) (Finset.card_image_le.trans Finset.card_univ.le)
  exact hw t (ht (w t) (Finset.mem_image_of_mem w (Finset.mem_univ t)))

variable (ev) in
/-- A bound with the completeness property exists (FW). -/
theorem arity_exists : ∃ k, ∀ c, KWise ev k c → ∃ t, ev t = c :=
  ⟨Fintype.card T, fun _ => kwise_card_T⟩

variable (ev) in
open Classical in
/-- The arity: the least `k` such that each `k`-wise realizable family is a column. -/
noncomputable def arity : ℕ := Nat.find (arity_exists ev)

/-- The arity is at most `k` if and only if `k`-wise realizability gives a column. -/
theorem arity_le_iff (k : ℕ) : arity ev ≤ k ↔ ∀ c, KWise ev k c → ∃ t, ev t = c := by
  classical
  unfold arity
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, h⟩ c hc
    exact h c (kwise_mono hm hc)
  · intro h
    exact ⟨k, le_rfl, h⟩

/-- At the arity, `k`-wise realizability gives a column. -/
theorem arity_spec : ∀ c, KWise ev (arity ev) c → ∃ t, ev t = c :=
  (arity_le_iff _).mp le_rfl

/-- Below the arity, one `k`-wise realizable family is not a column. -/
theorem lt_arity_iff (k : ℕ) : k < arity ev ↔ ∃ c, KWise ev k c ∧ ¬ ∃ t, ev t = c := by
  rw [← Nat.not_le, arity_le_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h fun c hc =>
      Classical.byContradiction fun ht => hn ⟨c, hc, ht⟩
  · rintro ⟨c, hc, ht⟩ h
    exact ht (h c hc)

/-- The arity is at most the number of columns. -/
theorem arity_le_card_T : arity ev ≤ Fintype.card T :=
  (arity_le_iff _).mpr fun _ => kwise_card_T

variable [Fintype X] in
/-- The arity is at most the number of rows. -/
theorem arity_le_card_X : arity ev ≤ Fintype.card X :=
  (arity_le_iff _).mpr fun _ h => real_univ_iff.mp (h _ Finset.card_univ.le)

end Arity

/-! ## Cores -/

section Cores

variable [DecidableEq X]

/-- Each unrealizable sample of `n` rows contains a core. -/
theorem exists_core_of_card {c : X → Ans} :
    ∀ (n : ℕ) (F : Finset X), F.card = n → ¬ Real ev F c → ∃ Y ⊆ F, IsCore ev Y c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F hn hF
    by_cases hall : ∀ y ∈ F, Real ev (F.erase y) c
    · exact ⟨F, subset_rfl, hF, hall⟩
    · obtain ⟨y, hy, hy'⟩ : ∃ y ∈ F, ¬ Real ev (F.erase y) c :=
        Classical.byContradiction fun h => hall fun y hy =>
          Classical.byContradiction fun h' => h ⟨y, hy, h'⟩
      obtain ⟨Y, hYs, hY⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hy) _ rfl hy'
      exact ⟨Y, hYs.trans (Finset.erase_subset _ _), hY⟩

/-- Each unrealizable sample contains a core. -/
theorem exists_core {F : Finset X} {c : X → Ans} (h : ¬ Real ev F c) :
    ∃ Y ⊆ F, IsCore ev Y c :=
  exists_core_of_card _ F rfl h

/-- PW in identity-submatrix form: the deletion realizers `w y` differ from `c` at `y` and agree
with `c` at each other row of the core. -/
theorem core_identity {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) :
    ∃ w : Y → T, (∀ y : Y, ev (w y) y.1 ≠ c y.1) ∧
      ∀ y y' : Y, y' ≠ y → ev (w y) y'.1 = c y'.1 := by
  choose w hw using fun y : Y => h.2 y.1 y.2
  have hoff : ∀ y y' : Y, y' ≠ y → ev (w y) y'.1 = c y'.1 := fun y y' hne =>
    hw y y'.1 (Finset.mem_erase.mpr ⟨fun e => hne (Subtype.ext e), y'.2⟩)
  refine ⟨w, fun y e => h.1 ⟨w y, fun z hz => ?_⟩, hoff⟩
  by_cases hzy : z = y.1
  · subst hzy
    exact e
  · exact hw y z (Finset.mem_erase.mpr ⟨hzy, hz⟩)

/-- The deletion realizers of a core are distinct columns, with distinct answer columns. -/
theorem core_injective {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) :
    ∃ w : Y → T, Function.Injective fun y => ev (w y) := by
  obtain ⟨w, hdiag, hoff⟩ := core_identity h
  refine ⟨w, fun y y' e => Classical.byContradiction fun hne => ?_⟩
  have e' := congrFun e y.1
  exact hdiag y (e'.trans (hoff y' y hne))

variable [Fintype X] [Fintype T] [DecidableEq Ans] in
/-- A core is not larger than the set of distinct columns. -/
theorem core_card_le_range {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) :
    Y.card ≤ (Finset.univ.image ev).card := by
  obtain ⟨w, hw⟩ := core_injective h
  have := Fintype.card_le_of_injective
    (fun y : Y => (⟨ev (w y), Finset.mem_image_of_mem ev (Finset.mem_univ _)⟩ :
      (Finset.univ.image ev : Finset (X → Ans))))
    fun y y' e => hw (congrArg Subtype.val e)
  rwa [Fintype.card_coe, Fintype.card_coe] at this

variable [Fintype T] in
/-- PW: a core has at most `|T|` rows. -/
theorem core_card_le {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) :
    Y.card ≤ Fintype.card T := by
  obtain ⟨w, hw⟩ := core_injective h
  have := Fintype.card_le_of_injective w fun y y' e => hw (congrArg ev e)
  rwa [Fintype.card_coe] at this

/-- A local, sound law accepts `c` on each proper subsample of a core `Y`. With `¬ Real Y c`, a
law that reads fewer than `|Y|` rows of `Y` is not complete on `Y`. -/
theorem core_lower {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) {ρ : Law X Ans}
    (hl : Local ρ) (hs : Sound ev ρ) {F : Finset X} (hF : F ⊆ Y) (hc : F.card < Y.card) :
    ρ F c := by
  obtain ⟨y, hy, hyF⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact real_implies_law hl hs (real_mono (fun z hz =>
    Finset.mem_erase.mpr ⟨fun e => by subst e; exact hyF hz, hF hz⟩) (h.2 y hy))

variable [Fintype T] in
/-- HI: on a core `Y` the arity of the restriction is `|Y|`. The only refuting sample of `Y` is
`Y` itself. -/
theorem arity_restrict_core {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) :
    arity (restrict ev Y) = Y.card := by
  apply le_antisymm
  · have := arity_le_card_X (ev := restrict ev Y)
    rwa [Fintype.card_coe] at this
  · refine Nat.le_of_not_lt fun hlt => ?_
    have hk : arity (restrict ev Y) ≤ Y.card - 1 := by omega
    obtain ⟨t, ht⟩ := (arity_le_iff _).mp hk (fun z => c z.1) fun F' hF' => by
      have hlt' : (F'.map (Function.Embedding.subtype _)).card < Y.card := by
        rw [Finset.card_map]
        omega
      obtain ⟨y, hy, hyF⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
      obtain ⟨t, ht⟩ := h.2 y hy
      refine ⟨t, fun z hz => ht z.1 (Finset.mem_erase.mpr ⟨fun e => hyF ?_, z.2⟩)⟩
      rw [← e]
      exact Finset.mem_map_of_mem (Function.Embedding.subtype _) hz
    exact h.1 ⟨t, fun z hz => congrFun ht ⟨z, hz⟩⟩

end Cores

/-! ## Discrepancy sets -/

section Discrepancy

variable [Fintype X] [DecidableEq Ans]

/-- A sample refutes `c` if and only if it meets each discrepancy set of `c`. -/
theorem not_real_iff_transversal {F : Finset X} {c : X → Ans} :
    ¬ Real ev F c ↔ Transversal ev F c := by
  simp only [Real, Transversal, D, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h t
    exact Classical.byContradiction fun hn => h ⟨t, fun z hz =>
      Classical.byContradiction fun e => hn ⟨z, hz, e⟩⟩
  · rintro h ⟨t, ht⟩
    obtain ⟨z, hz, e⟩ := h t
    exact e (ht z hz)

variable [DecidableEq X] in
/-- A core of `c` is a minimal transversal of the discrepancy family of each total family `c'`
that agrees with `c` on the core. -/
theorem core_minTransversal {Y : Finset X} {c c' : X → Ans} (h : IsCore ev Y c)
    (hc : ∀ z ∈ Y, c z = c' z) : MinTransversal ev Y c' := by
  refine ⟨not_real_iff_transversal.mp fun hr => h.1 ((real_local Y c c' hc).mpr hr),
    fun y hy ht => ?_⟩
  refine not_real_iff_transversal.mpr ht ?_
  exact (real_local _ c c' fun z hz => hc z (Finset.mem_of_mem_erase hz)).mp (h.2 y hy)

variable [DecidableEq X] in
/-- A minimal transversal of a total family `c` is a core of `c`, and `c` is not a column. -/
theorem minTransversal_core {Y : Finset X} {c : X → Ans} (h : MinTransversal ev Y c) :
    IsCore ev Y c ∧ ¬ ∃ t, ev t = c := by
  have hY : ¬ Real ev Y c := not_real_iff_transversal.mpr h.1
  refine ⟨⟨hY, fun y hy => Classical.byContradiction fun hn =>
    h.2 y hy (not_real_iff_transversal.mp hn)⟩, fun ⟨t, ht⟩ => hY ⟨t, fun z _ => by rw [ht]⟩⟩

end Discrepancy

/-! ## The hereditary number -/

section Hered

variable [Fintype X] [DecidableEq X]

variable (ev) in
/-- A bound on the core sizes exists: the number of rows. -/
theorem hered_exists : ∃ n, ∀ (Y : Finset X) c, IsCore ev Y c → Y.card ≤ n :=
  ⟨Fintype.card X, fun Y _ _ => Finset.card_le_univ Y⟩

variable (ev) in
open Classical in
/-- The hereditary number: the least bound on the core sizes, that is, the largest core. -/
noncomputable def H : ℕ := Nat.find (hered_exists ev)

/-- Each core has at most `H` rows. -/
theorem core_le_H {Y : Finset X} {c : X → Ans} (h : IsCore ev Y c) : Y.card ≤ H ev := by
  classical
  unfold H
  exact Nat.find_spec (hered_exists ev) Y c h

/-- A bound on all cores bounds `H`. -/
theorem H_le_of_cores {k : ℕ} (h : ∀ (Y : Finset X) c, IsCore ev Y c → Y.card ≤ k) :
    H ev ≤ k := by
  classical
  unfold H
  exact Nat.find_min' _ h

/-- If a core exists, a core of `H` rows exists. -/
theorem H_attained (h : ∃ (Y : Finset X) (c : X → Ans), IsCore ev Y c) :
    ∃ (Y : Finset X) (c : X → Ans), IsCore ev Y c ∧ Y.card = H ev := by
  obtain ⟨Y₀, c₀, h₀⟩ := h
  cases hH : H ev with
  | zero => exact ⟨Y₀, c₀, h₀, Nat.le_zero.mp (hH ▸ core_le_H h₀)⟩
  | succ n =>
    have hmin : ¬ ∀ (Y : Finset X) c, IsCore ev Y c → Y.card ≤ n := fun hn => by
      have := H_le_of_cores hn
      omega
    obtain ⟨Y, c, hY, hl⟩ : ∃ (Y : Finset X) (c : X → Ans), IsCore ev Y c ∧ ¬ Y.card ≤ n :=
      Classical.byContradiction fun hn => hmin fun Y c hY =>
        Classical.byContradiction fun hl => hn ⟨Y, c, hY, hl⟩
    have := core_le_H hY
    exact ⟨Y, c, hY, by omega⟩

variable [DecidableEq Ans] in
/-- `H` is the largest minimal transversal of the discrepancy family of a nonrealizable total
family. -/
theorem H_minTransversal :
    (∀ (Y : Finset X) c, MinTransversal ev Y c → Y.card ≤ H ev) ∧
      ((∃ (Y : Finset X) (c : X → Ans), MinTransversal ev Y c) →
        ∃ (Y : Finset X) (c : X → Ans), (¬ ∃ t, ev t = c) ∧ MinTransversal ev Y c ∧ Y.card = H ev) := by
  refine ⟨fun Y c h => core_le_H (minTransversal_core h).1, fun ⟨Y₀, c₀, h₀⟩ => ?_⟩
  obtain ⟨Y, c, hY, hl⟩ := H_attained ⟨Y₀, c₀, (minTransversal_core h₀).1⟩
  refine ⟨Y, c, fun ⟨t, ht⟩ => hY.1 ⟨t, fun z _ => by rw [ht]⟩,
    core_minTransversal hY fun _ _ => rfl, hl⟩

variable [Fintype T] [DecidableEq Ans] in
/-- `H` is at most the number of distinct columns. -/
theorem H_le_range : H ev ≤ (Finset.univ.image ev).card :=
  H_le_of_cores fun _ _ h => core_card_le_range h

variable [Fintype T] in
/-- `H` is at most the number of columns. -/
theorem H_le_card_T : H ev ≤ Fintype.card T :=
  H_le_of_cores fun _ _ h => core_card_le h

/-- `H` is at most the number of rows. -/
theorem H_le_card_X : H ev ≤ Fintype.card X :=
  H_le_of_cores fun Y _ _ => Finset.card_le_univ Y

variable [Fintype T] in
/-- A bound on all cores bounds the arity. -/
theorem arity_le_of_cores {k : ℕ} (h : ∀ (Y : Finset X) c, IsCore ev Y c → Y.card ≤ k) :
    arity ev ≤ k := by
  refine (arity_le_iff _).mpr fun c hc => Classical.byContradiction fun hn => ?_
  obtain ⟨Y, -, hY⟩ := exists_core (fun hr => hn (real_univ_iff.mp hr))
  exact hY.1 (hc Y (h Y c hY))

variable [Fintype T] in
/-- `a ≤ H`. -/
theorem arity_le_H : arity ev ≤ H ev :=
  arity_le_of_cores fun _ _ h => core_le_H h

/-! ## Restriction to a row subdomain -/

variable [Fintype T]

/-- HI: each restriction has arity at most `H`. A family on `Y` that is not a column extends to
a total family with a core inside `Y`. -/
theorem arity_restrict_le_H (Y : Finset X) : arity (restrict ev Y) ≤ H ev := by
  refine (arity_le_iff _).mpr fun c' hc' => Classical.byContradiction fun hn => ?_
  obtain ⟨t₀, -⟩ := hc' ∅ (by simp)
  let c : X → Ans := fun z => if hz : z ∈ Y then c' ⟨z, hz⟩ else ev t₀ z
  have hY : ¬ Real ev Y c := fun ⟨t, ht⟩ => hn ⟨t, funext fun z => by
    have := ht z.1 z.2
    simp only [c, dif_pos z.2] at this
    exact this⟩
  obtain ⟨Z, hZY, hZ⟩ := exists_core hY
  have hcard : (Z.subtype (· ∈ Y)).card ≤ H ev := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem fun z hz => hZY hz]
    exact core_le_H hZ
  obtain ⟨t, ht⟩ := hc' _ hcard
  refine hZ.1 ⟨t, fun z hz => ?_⟩
  have := ht ⟨z, hZY hz⟩ (Finset.mem_subtype.mpr hz)
  simp only [restrict] at this
  simp only [c, dif_pos (hZY hz)]
  exact this

/-- HI: `H` is the largest arity of a restriction to a row subdomain, and one restriction attains
it. -/
theorem H_eq_sup_restrict :
    (∀ Y : Finset X, arity (restrict ev Y) ≤ H ev) ∧
      ∃ Y : Finset X, arity (restrict ev Y) = H ev := by
  refine ⟨arity_restrict_le_H, ?_⟩
  by_cases hc : ∃ (Y : Finset X) (c : X → Ans), IsCore ev Y c
  · obtain ⟨Y, c, hY, hl⟩ := H_attained hc
    exact ⟨Y, (arity_restrict_core hY).trans hl⟩
  · have h0 : H ev = 0 := Nat.le_zero.mp (H_le_of_cores fun Y c hY => absurd ⟨Y, c, hY⟩ hc)
    refine ⟨∅, ?_⟩
    have := arity_le_card_X (ev := restrict ev ∅)
    rw [Fintype.card_coe, Finset.card_empty] at this
    omega

end Hered

end Minerva.Affect.TrajectoryRowLocal


/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryRowLocal.real_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.real_local

/-- info: 'Minerva.Affect.TrajectoryRowLocal.real_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.real_sound

/-- info: 'Minerva.Affect.TrajectoryRowLocal.real_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.real_mono

/-- info: 'Minerva.Affect.TrajectoryRowLocal.real_implies_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.real_implies_law

/-- info: 'Minerva.Affect.TrajectoryRowLocal.complete_iff_kwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.complete_iff_kwise

/-- info: 'Minerva.Affect.TrajectoryRowLocal.kwise_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.kwise_mono

/-- info: 'Minerva.Affect.TrajectoryRowLocal.real_univ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.real_univ_iff

/-- info: 'Minerva.Affect.TrajectoryRowLocal.kwise_card_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.kwise_card_T

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_exists

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_le_iff

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_spec

/-- info: 'Minerva.Affect.TrajectoryRowLocal.lt_arity_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.lt_arity_iff

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_le_card_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_le_card_T

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_le_card_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_le_card_X

/-- info: 'Minerva.Affect.TrajectoryRowLocal.exists_core_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.exists_core_of_card

/-- info: 'Minerva.Affect.TrajectoryRowLocal.exists_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.exists_core

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_identity

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_injective

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_card_le_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_card_le_range

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_card_le

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_lower

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_restrict_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_restrict_core

/-- info: 'Minerva.Affect.TrajectoryRowLocal.not_real_iff_transversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.not_real_iff_transversal

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_minTransversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_minTransversal

/-- info: 'Minerva.Affect.TrajectoryRowLocal.minTransversal_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.minTransversal_core

/-- info: 'Minerva.Affect.TrajectoryRowLocal.hered_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.hered_exists

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H

/-- info: 'Minerva.Affect.TrajectoryRowLocal.core_le_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.core_le_H

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_le_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_le_of_cores

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_attained

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_minTransversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_minTransversal

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_le_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_le_range

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_le_card_T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_le_card_T

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_le_card_X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_le_card_X

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_le_of_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_le_of_cores

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_le_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_le_H

/-- info: 'Minerva.Affect.TrajectoryRowLocal.arity_restrict_le_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.arity_restrict_le_H

/-- info: 'Minerva.Affect.TrajectoryRowLocal.H_eq_sup_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRowLocal.H_eq_sup_restrict
