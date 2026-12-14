import MinervaOrder.FairClosure
import MinervaOrder.SignedFeedback

/-!
# The signed envelope and the fork (S834)

The question. and proposed feedback rules for the doors that may fork an
inflationary network: a fork needs a positive circuit with two negative arcs, a mutual
inhibition, or a cycle of the antitone subgraph, and the admission check is a parity
search. The report refuted every one of them with a two-station race, and the
prompt asked for the theory that survives. This module is the statement lane's answer: a
fork is a transient inhibition, not a circuit; the exact universal rule on a declared
envelope of signed dependencies is one pattern; and the discipline of the update, one
level at a time or a jump to the target, decides whether a negative self-arc is harmless.

The model. A finite station set `ι` with heights `h`; a state is a vector of naturals
below the heights (`Box`), so every local carrier is a finite chain and the carrier of
states is finite. A network is a map of the box into itself (`Net`), inflationary when
it never lowers a coordinate. Station `i` is enabled when its target exceeds its value
(`Enabled`); the unit action raises the enabled station by one level (`unit`), the jump
action writes its target (`jump`). A fork is two distinct fixed points reachable from one
seed by unit actions (`Fork`). A raw signed arc `j → i` is witnessed by a lawful raise of
`j` inside the box that moves the target of `i` (`Arc`).

What the module owns:

* the exact fork condition: with an inflationary network, fork-freedom from a seed is
  determinacy of the unit family (`not_fork_iff_determinate`) and so local confluence of
  strict steps on the cone (`not_fork_iff_localConfluent`), by the fair-closure kernel;
  persistence of enabledness is sufficient (`not_fork_of_persistent`);
* the disabling peak: every fork has a reachable state with two enabled stations one of
  which disables the other (`fork_disabling_peak`), hence a negative cross arc
  (`fork_negArc`); no circuit enters the statement;
* the sound rule: without negative cross arcs every unit action is monotone
  (`unit_mono`), so every seed reaches its least fixed point on every fair schedule
  (`leastClosure_of_noCrossNegative`) and never forks (`not_fork_of_noCrossNegative`);
  a negative in-arc forces a positive self-arc at its head (`posSelf_of_negArc`);
* the exact envelope law: for a declared envelope of allowed signed arcs on active
  stations, every inflationary realization is fork-free from every seed exactly when no
  station with an allowed positive self-arc has an allowed negative cross in-arc
  (`safe_iff`); the necessity carrier is one inhibited station (`inhibit`, `inhibit_fork`);
* the jump discipline: without any negative arc the jump family is monotone
  (`jump_mono`) and reaches the least fixed point (`leastClosure_jump_of_noNegative`);
  on Boolean heights the two disciplines coincide (`jump_eq_unit_of_boolean`);
* the carriers decided at their size: the feedforward race forks under unit updates
  while every circuit of its raw graph is all-positive (`raceNet_fork`,
  `raceGlobal_circuits_positive`), which refutes the even-negative rule; the two-chain
  network with one negative self-arc is fork-free under unit updates by the sound rule
  and forks under jumps (`jumpNet_unit_forkFree`, `jumpNet_jump_not_determinate`), so the
  self-arc exclusion is load-bearing for the jump discipline.

Non-claims. No circuit condition is necessary for a fork, and none is stated. The
envelope law is universal over realizations; a concrete network may violate the rule and
still converge, and the exact jump-envelope law for chains above height one is not
stated. No repair certificate, normal form, or event calculus enters; the work
packages beyond the audited baseline stay with the report.
-/

namespace MinervaOrder.SignedEnvelope

open MinervaOrder.FairClosure

variable {ι : Type*} [DecidableEq ι]

/-! ## The box, its raises, and the two disciplines -/

/-- A state below the heights: one natural per station, at most the height. -/
abbrev Box (h : ι → ℕ) := {x : ι → ℕ // x ≤ h}

/-- The box is finite: it embeds into the product of the finite chains. -/
instance instFiniteBox [Fintype ι] (h : ι → ℕ) : Finite (Box h) :=
  Finite.of_injective
    (fun x : Box h => fun i => (⟨x.1 i, Nat.lt_succ_of_le (x.2 i)⟩ : Fin (h i + 1)))
    (fun x y hxy => Subtype.ext (funext fun i => by simpa using congrFun hxy i))

/-- A network on the box: the synchronous target of every station. -/
abbrev Net (h : ι → ℕ) := Box h → Box h

variable {h : ι → ℕ}

/-- Every target is at or above the current value. -/
def Inflationary (F : Net h) : Prop := ∀ x, x ≤ F x

/-- Raise coordinate `j` by one level, lawful below the height. -/
def raise (x : Box h) (j : ι) (hj : x.1 j < h j) : Box h :=
  ⟨SignedFeedback.raise j x.1, fun k => by
    by_cases hk : k = j
    · subst hk; simp only [SignedFeedback.raise, Function.update_self]; omega
    · simp only [SignedFeedback.raise, Function.update_of_ne hk]; exact x.2 k⟩

@[simp] theorem raise_apply_self (x : Box h) (j : ι) (hj : x.1 j < h j) :
    (raise x j hj).1 j = x.1 j + 1 := by
  simp [raise, SignedFeedback.raise]

@[simp] theorem raise_apply_ne (x : Box h) {j k : ι} (hj : x.1 j < h j) (hk : k ≠ j) :
    (raise x j hj).1 k = x.1 k := by
  simp [raise, SignedFeedback.raise, hk]

theorem raise_val (x : Box h) (j : ι) (hj : x.1 j < h j) :
    (raise x j hj).1 = SignedFeedback.raise j x.1 := rfl

theorem le_raise (x : Box h) (j : ι) (hj : x.1 j < h j) : x ≤ raise x j hj := by
  intro k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem raise_ne (x : Box h) (j : ι) (hj : x.1 j < h j) : raise x j hj ≠ x := by
  intro heq
  have := congrArg (fun y : Box h => y.1 j) heq
  simp at this

/-- Raises of distinct stations commute. -/
theorem raise_comm (x : Box h) {i j : ι} (hij : i ≠ j) (hi : x.1 i < h i) (hj : x.1 j < h j)
    (hi' : (raise x j hj).1 i < h i) (hj' : (raise x i hi).1 j < h j) :
    raise (raise x j hj) i hi' = raise (raise x i hi) j hj' := by
  apply Subtype.ext
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

/-- Station `i` is enabled: its target exceeds its value. -/
def Enabled (F : Net h) (x : Box h) (i : ι) : Prop := x.1 i < (F x).1 i

instance (F : Net h) (x : Box h) (i : ι) : Decidable (Enabled F x i) :=
  inferInstanceAs (Decidable (x.1 i < (F x).1 i))

omit [DecidableEq ι] in
@[simp] theorem enabled_iff (F : Net h) (x : Box h) (i : ι) :
    Enabled F x i ↔ x.1 i < (F x).1 i := Iff.rfl

omit [DecidableEq ι] in
theorem Enabled.lt_height {F : Net h} {x : Box h} {i : ι} (hx : Enabled F x i) : x.1 i < h i :=
  lt_of_lt_of_le hx ((F x).2 i)

/-- Fire an enabled station: one level toward its target. -/
def fire (F : Net h) (x : Box h) (i : ι) (hx : Enabled F x i) : Box h :=
  raise x i hx.lt_height

/-- The unit action of station `i`: one level when enabled, else the identity. -/
def unit (F : Net h) (i : ι) (x : Box h) : Box h :=
  if hx : Enabled F x i then fire F x i hx else x

/-- The jump action of station `i`: write the target. -/
def jump (F : Net h) (i : ι) (x : Box h) : Box h :=
  ⟨Function.update x.1 i ((F x).1 i), fun k => by
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact (F x).2 k
    · simp only [Function.update_of_ne hk]; exact x.2 k⟩

theorem unit_of_enabled {F : Net h} {x : Box h} {i : ι} (hx : Enabled F x i) :
    unit F i x = fire F x i hx := by unfold unit; rw [dif_pos hx]

theorem unit_of_not_enabled {F : Net h} {x : Box h} {i : ι} (hx : ¬Enabled F x i) :
    unit F i x = x := by unfold unit; rw [dif_neg hx]

theorem le_unit (F : Net h) (i : ι) (x : Box h) : x ≤ unit F i x := by
  unfold unit
  split_ifs
  · exact le_raise _ _ _
  · exact le_rfl

theorem unit_ne_iff (F : Net h) (i : ι) (x : Box h) : unit F i x ≠ x ↔ Enabled F x i := by
  constructor
  · intro hne
    by_contra hx
    exact hne (unit_of_not_enabled hx)
  · intro hx
    rw [unit_of_enabled hx]
    exact raise_ne _ _ _

/-- A strict step of the unit family fires one enabled station. -/
theorem step_unit_iff (F : Net h) (x y : Box h) :
    Step (unit F) x y ↔ ∃ i, ∃ hx : Enabled F x i, y = fire F x i hx := by
  constructor
  · rintro ⟨i, hne, rfl⟩
    have hx := (unit_ne_iff F i x).mp hne
    exact ⟨i, hx, unit_of_enabled hx⟩
  · rintro ⟨i, hx, rfl⟩
    exact ⟨i, (unit_ne_iff F i x).mpr hx, unit_of_enabled hx⟩

theorem le_jump {F : Net h} (hF : Inflationary F) (i : ι) (x : Box h) : x ≤ jump F i x := by
  intro k
  by_cases hk : k = i
  · subst hk; simp only [jump, Function.update_self]; exact hF x k
  · simp [jump, hk]

/-- The unit family and the network share their fixed points. -/
theorem commonFixed_unit_iff {F : Net h} (hF : Inflationary F) (x : Box h) :
    CommonFixed (unit F) x ↔ F x = x := by
  constructor
  · intro hx
    apply Subtype.ext
    funext i
    have hni : ¬Enabled F x i := fun he => (unit_ne_iff F i x).mpr he (hx i)
    exact le_antisymm (not_lt.mp hni) (hF x i)
  · intro hfx i
    apply unit_of_not_enabled
    rw [enabled_iff, hfx]
    exact lt_irrefl _

/-- The jump family and the network share their fixed points. -/
theorem commonFixed_jump_iff (F : Net h) (x : Box h) : CommonFixed (jump F) x ↔ F x = x := by
  constructor
  · intro hx
    apply Subtype.ext
    funext i
    have := congrArg (fun y : Box h => y.1 i) (hx i)
    simpa [jump] using this
  · intro hfx i
    apply Subtype.ext
    funext k
    by_cases hk : k = i
    · subst hk; simp [jump, hfx]
    · simp [jump, hk]

/-- On Boolean heights the jump is the unit raise. -/
theorem jump_eq_unit_of_boolean {F : Net h} (hF : Inflationary F) (hb : ∀ k, h k ≤ 1) :
    jump F = unit F := by
  funext i x
  apply Subtype.ext
  funext k
  by_cases hk : k = i
  · subst hk
    by_cases hx : Enabled F x k
    · rw [unit_of_enabled hx]
      have h1 : (F x).1 k ≤ h k := (F x).2 k
      have h2 := hb k
      have h3 : x.1 k < (F x).1 k := hx
      simp only [jump, Function.update_self, fire, raise_apply_self]
      omega
    · rw [unit_of_not_enabled hx]
      have h3 : ¬x.1 k < (F x).1 k := hx
      simp only [jump, Function.update_self]
      exact le_antisymm (not_lt.mp h3) (hF x k)
  · by_cases hx : Enabled F x i
    · rw [unit_of_enabled hx]; simp [jump, fire, hk]
    · rw [unit_of_not_enabled hx]; simp [jump, hk]

/-! ## Forks, determinacy, and the disabling peak -/

/-- Two distinct fixed points reachable from one seed by unit actions. -/
def Fork (F : Net h) (s : Box h) : Prop :=
  ∃ p q, Reachable (unit F) s p ∧ Reachable (unit F) s q ∧ F p = p ∧ F q = q ∧ p ≠ q

theorem unit_inflationaryOn (F : Net h) (s : Box h) : InflationaryOn (unit F) s :=
  fun x _ i => le_unit F i x

omit [DecidableEq ι] in
theorem Reachable.trans' {U : ι → Box h → Box h} {a x y : Box h} (hx : Reachable U a x)
    (hy : Reachable U x y) : Reachable U a y := by
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨v ++ w, by rw [stepWord_append]⟩

/-- Fork-freedom is determinacy of the unit family. -/
theorem not_fork_iff_determinate [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F) (s : Box h) :
    ¬Fork F s ↔ Determinate (unit F) s := by
  constructor
  · intro hnf
    have hpot := isPotential_of_finite (unit_inflationaryOn F s)
    obtain ⟨σ₀, hσ₀⟩ := exists_fair (ι := ι)
    obtain ⟨p, hp, T, hT⟩ := hpot.fair_stabilizes hσ₀
    have hpr : Reachable (unit F) s p := by rw [← hT T le_rfl]; exact reachable_run _ _ _ _
    refine ⟨p, fun σ hσ => ?_⟩
    obtain ⟨z, hz, T', hT'⟩ := hpot.fair_stabilizes hσ
    have hzr : Reachable (unit F) s z := by rw [← hT' T' le_rfl]; exact reachable_run _ _ _ _
    have hzp : z = p := by
      by_contra hne
      exact hnf ⟨z, p, hzr, hpr, (commonFixed_unit_iff hF z).mp hz,
        (commonFixed_unit_iff hF p).mp hp, hne⟩
    rw [← hzp]
    exact ⟨T', hT'⟩
  · rintro hdet ⟨p, q, hp, hq, hfp, hfq, hne⟩
    exact hne (SignedFeedback.Determinate.eq_of_reachable hdet
      ((commonFixed_unit_iff hF p).mpr hfp) hp ((commonFixed_unit_iff hF q).mpr hfq) hq)

/-- Fork-freedom is local confluence of strict unit steps on the cone. -/
theorem not_fork_iff_localConfluent [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F) (s : Box h) :
    ¬Fork F s ↔ LocalConfluentOn (unit F) (Reachable (unit F) s) := by
  rw [not_fork_iff_determinate hF s]
  exact determinate_iff_localConfluent (isPotential_of_finite (unit_inflationaryOn F s))

/-- Firing one enabled station never disables another enabled station, on a set. -/
def Persistent (F : Net h) (R : Box h → Prop) : Prop :=
  ∀ x, R x → ∀ i j, i ≠ j → ∀ (_ : Enabled F x i) (hj : Enabled F x j),
    Enabled F (fire F x j hj) i

/-- Two enabled stations that keep each other enabled close a diamond. -/
theorem diamond {F : Net h} {x : Box h} {i j : ι} (hij : i ≠ j) (hi : Enabled F x i)
    (hj : Enabled F x j) (hij' : Enabled F (fire F x j hj) i)
    (hji' : Enabled F (fire F x i hi) j) :
    Relation.Join (Reduces (unit F)) (fire F x i hi) (fire F x j hj) := by
  refine ⟨fire F (fire F x j hj) i hij', Relation.ReflTransGen.single ?_,
    Relation.ReflTransGen.single ?_⟩
  · refine ⟨j, (unit_ne_iff F j (fire F x i hi)).mpr hji', ?_⟩
    rw [unit_of_enabled hji']
    exact (raise_comm x hij _ _ _ _).symm
  · exact ⟨i, (unit_ne_iff F i (fire F x j hj)).mpr hij', unit_of_enabled hij'⟩

/-- Persistence on a set gives local confluence there. -/
theorem localConfluent_of_persistent {F : Net h} {R : Box h → Prop} (hpers : Persistent F R) :
    LocalConfluentOn (unit F) R := by
  intro x hx y z hy hz
  obtain ⟨i, hi, rfl⟩ := (step_unit_iff F x y).mp hy
  obtain ⟨j, hj, rfl⟩ := (step_unit_iff F x z).mp hz
  by_cases hij : i = j
  · subst hij
    exact ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · exact diamond hij hi hj (hpers x hx i j hij hi hj) (hpers x hx j i (Ne.symm hij) hj hi)

/-- A persistent cone never forks. -/
theorem not_fork_of_persistent [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F) (s : Box h)
    (hpers : Persistent F (Reachable (unit F) s)) : ¬Fork F s :=
  (not_fork_iff_localConfluent hF s).mpr (localConfluent_of_persistent hpers)

/-- Every fork has a reachable state with two enabled stations, one of which the other
disables: after the raise, the disabled station's target is its unchanged value. -/
theorem fork_disabling_peak [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F) {s : Box h}
    (hfork : Fork F s) :
    ∃ x, Reachable (unit F) s x ∧ ∃ i j, i ≠ j ∧ ∃ (_ : Enabled F x i) (hj : Enabled F x j),
      (F (fire F x j hj)).1 i = x.1 i := by
  have hnl : ¬LocalConfluentOn (unit F) (Reachable (unit F) s) :=
    fun hl => (not_fork_iff_localConfluent hF s).mpr hl hfork
  simp only [LocalConfluentOn, not_forall, exists_prop] at hnl
  obtain ⟨x, hx, y, z, hy, hz, hjoin⟩ := hnl
  obtain ⟨i, hi, rfl⟩ := (step_unit_iff F x y).mp hy
  obtain ⟨j, hj, rfl⟩ := (step_unit_iff F x z).mp hz
  have hij : i ≠ j := by
    rintro rfl
    exact hjoin ⟨_, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have key : ∀ (i j : ι) (hij : i ≠ j) (hj : Enabled F x j),
      (F (fire F x j hj)).1 i ≠ x.1 i → Enabled F (fire F x j hj) i := by
    intro i j hij hj hne
    have h1 : (fire F x j hj).1 i = x.1 i := raise_apply_ne _ _ hij
    have h2 : x.1 i ≤ (F (fire F x j hj)).1 i := by
      have := hF (fire F x j hj) i
      rwa [h1] at this
    show (fire F x j hj).1 i < (F (fire F x j hj)).1 i
    rw [h1]
    exact lt_of_le_of_ne h2 (Ne.symm hne)
  by_cases hA : (F (fire F x j hj)).1 i = x.1 i
  · exact ⟨x, hx, i, j, hij, hi, hj, hA⟩
  by_cases hB : (F (fire F x i hi)).1 j = x.1 j
  · exact ⟨x, hx, j, i, Ne.symm hij, hj, hi, hB⟩
  exact absurd (diamond hij hi hj (key i j hij hj hA) (key j i (Ne.symm hij) hi hB)) hjoin

/-! ## Raw signed arcs inside the box -/

/-- The raw signed arc `j → i`: a lawful raise of `j` inside the box moves the target of
`i` in the direction `s`. Both signs may hold on one pair. -/
def Arc (F : Net h) (j i : ι) (s : ℤˣ) : Prop :=
  ∃ x : Box h, ∃ hj : x.1 j < h j,
    (s = 1 ∧ (F x).1 i < (F (raise x j hj)).1 i) ∨ (s = -1 ∧ (F (raise x j hj)).1 i < (F x).1 i)

theorem arc_pos_iff {F : Net h} {j i : ι} :
    Arc F j i 1 ↔ ∃ x : Box h, ∃ hj : x.1 j < h j, (F x).1 i < (F (raise x j hj)).1 i := by
  constructor
  · rintro ⟨x, hj, ⟨_, h⟩ | ⟨h1, _⟩⟩
    · exact ⟨x, hj, h⟩
    · exact absurd h1 (by decide)
  · rintro ⟨x, hj, h⟩; exact ⟨x, hj, Or.inl ⟨rfl, h⟩⟩

theorem arc_neg_iff {F : Net h} {j i : ι} :
    Arc F j i (-1) ↔ ∃ x : Box h, ∃ hj : x.1 j < h j, (F (raise x j hj)).1 i < (F x).1 i := by
  constructor
  · rintro ⟨x, hj, ⟨h1, _⟩ | ⟨_, h⟩⟩
    · exact absurd h1 (by decide)
    · exact ⟨x, hj, h⟩
  · rintro ⟨x, hj, h⟩; exact ⟨x, hj, Or.inr ⟨rfl, h⟩⟩

/-- The disabling peak is a negative cross arc with a reachable witness. -/
theorem fork_negArc [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F) {s : Box h}
    (hfork : Fork F s) : ∃ j i, j ≠ i ∧ Arc F j i (-1) := by
  obtain ⟨x, _, i, j, hij, hi, hj, heq⟩ := fork_disabling_peak hF hfork
  refine ⟨j, i, Ne.symm hij, arc_neg_iff.mpr ⟨x, hj.lt_height, ?_⟩⟩
  rw [fire] at heq
  rw [heq]
  exact hi

/-- Without negative arcs from the stations that rise, the target of `i` cannot fall along
a comparable pair. -/
theorem mono_of_no_negArc [Fintype ι] {F : Net h} {i : ι} (P : ι → Prop)
    (hno : ∀ j, P j → ¬Arc F j i (-1)) :
    ∀ (d : ℕ) (x y : Box h), SignedFeedback.dist x.1 y.1 = d → x ≤ y →
      (∀ j, x.1 j < y.1 j → P j) → (F x).1 i ≤ (F y).1 i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x y hd hxy hP
  by_cases hxy' : x = y
  · subst hxy'; exact le_rfl
  obtain ⟨j, hj⟩ : ∃ j, x.1 j ≠ y.1 j := by
    by_contra hall
    exact hxy' (Subtype.ext (funext fun k => by
      by_contra hk
      exact hall ⟨k, hk⟩))
  have hjlt : x.1 j < y.1 j := lt_of_le_of_ne (hxy j) hj
  have hjh : x.1 j < h j := lt_of_lt_of_le hjlt (y.2 j)
  have hx'y : raise x j hjh ≤ y := by
    intro k
    by_cases hk : k = j
    · subst hk; simp; omega
    · simp [hk]; exact hxy k
  have h1 : (F x).1 i ≤ (F (raise x j hjh)).1 i := by
    by_contra hlt
    exact hno j (hP j hjlt) (arc_neg_iff.mpr ⟨x, hjh, not_le.mp hlt⟩)
  have h2 : (F (raise x j hjh)).1 i ≤ (F y).1 i := by
    refine ih _ (hd ▸ SignedFeedback.dist_raise_lt hjlt) (raise x j hjh) y rfl hx'y ?_
    intro k hk
    exact hP k (lt_of_le_of_lt (le_raise x j hjh k) hk)
  exact h1.trans h2

/-- Cross monotonicity: with no negative cross arc into `i`, the target of `i` is monotone
in the other coordinates. -/
theorem crossMono [Fintype ι] {F : Net h} {i : ι} (hno : ∀ j, j ≠ i → ¬Arc F j i (-1)) {x y : Box h}
    (hxy : x ≤ y) (hi : x.1 i = y.1 i) : (F x).1 i ≤ (F y).1 i :=
  mono_of_no_negArc (fun j => j ≠ i) hno _ x y rfl hxy fun j hj => by
    rintro rfl; omega

/-- Full monotonicity: with no negative arc into `i`, the target of `i` is monotone. -/
theorem fullMono [Fintype ι] {F : Net h} {i : ι} (hno : ∀ j, ¬Arc F j i (-1)) {x y : Box h} (hxy : x ≤ y) :
    (F x).1 i ≤ (F y).1 i :=
  mono_of_no_negArc (fun _ => True) (fun j _ => hno j) _ x y rfl hxy fun _ _ => trivial

/-! ## The sound rule: no negative cross arc -/

/-- No negative arc between distinct stations. -/
def NoCrossNegative (F : Net h) : Prop := ∀ j i, j ≠ i → ¬Arc F j i (-1)

/-- No negative arc at all, self-arcs included. -/
def NoNegative (F : Net h) : Prop := ∀ j i, ¬Arc F j i (-1)

/-- Without negative cross arcs every unit action is monotone: the chain premise keeps one
raise from overshooting a larger state. -/
theorem unit_mono [Fintype ι] {F : Net h} (hno : NoCrossNegative F) (i : ι) :
    Monotone (unit F i) := by
  intro x y hxy
  unfold unit
  split_ifs with hx hy hy
  · intro k
    by_cases hk : k = i
    · subst hk; simp only [fire, raise_apply_self]; exact Nat.succ_le_succ (hxy k)
    · simp only [fire, raise_apply_ne _ _ hk]; exact hxy k
  · intro k
    by_cases hk : k = i
    · subst hk
      simp only [fire, raise_apply_self]
      rcases lt_or_eq_of_le (hxy k) with hlt | heq
      · exact hlt
      · exfalso
        have h1 : (F x).1 k ≤ (F y).1 k := crossMono (fun j hj => hno j k hj) hxy heq
        have h2 : ¬y.1 k < (F y).1 k := hy
        have h3 : x.1 k < (F x).1 k := hx
        exact h2 (lt_of_lt_of_le (by rw [← heq]; exact h3) h1)
    · simp only [fire, raise_apply_ne _ _ hk]; exact hxy k
  · exact hxy.trans (le_raise _ _ _)
  · exact hxy

/-- Without negative arcs every jump action is monotone. -/
theorem jump_mono [Fintype ι] {F : Net h} (hno : NoNegative F) (i : ι) : Monotone (jump F i) := by
  intro x y hxy k
  by_cases hk : k = i
  · subst hk; simp only [jump, Function.update_self]; exact fullMono (fun j => hno j k) hxy
  · simp only [jump, Function.update_of_ne hk]; exact hxy k

/-- Without negative cross arcs every seed reaches its least fixed point on every fair
schedule of unit actions. -/
theorem leastClosure_of_noCrossNegative [Fintype ι] [Nonempty ι] {F : Net h}
    (hno : NoCrossNegative F) (s : Box h) : LeastClosure (unit F) s :=
  leastClosure_of_monotone s (fun i x => le_unit F i x) (unit_mono hno)

/-- Without negative arcs every seed reaches its least fixed point on every fair schedule
of jump actions. -/
theorem leastClosure_jump_of_noNegative [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F)
    (hno : NoNegative F) (s : Box h) : LeastClosure (jump F) s :=
  leastClosure_of_monotone s (le_jump hF) (jump_mono hno)

omit [DecidableEq ι] in
theorem LeastClosure.determinate {U : ι → Box h → Box h} {s : Box h} (h : LeastClosure U s) :
    Determinate U s := by
  obtain ⟨p, _, hall⟩ := h
  exact ⟨p, hall⟩

/-- The sound seed-free rule: without negative cross arcs no seed forks. -/
theorem not_fork_of_noCrossNegative [Fintype ι] [Nonempty ι] {F : Net h} (hF : Inflationary F)
    (hno : NoCrossNegative F) (s : Box h) : ¬Fork F s :=
  (not_fork_iff_determinate hF s).mpr
    (LeastClosure.determinate (leastClosure_of_noCrossNegative hno s))

/-- A target below its height somewhere has a positive self-arc: raising the station to its
height must raise the target to the height. -/
theorem posSelf_of_lt {F : Net h} (hF : Inflationary F) {i : ι} :
    ∀ (d : ℕ) (y : Box h), h i - y.1 i = d → (F y).1 i < h i → Arc F i i 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro y hd hlt
  have hy : y.1 i < h i := lt_of_le_of_lt (hF y i) hlt
  by_cases hup : (F y).1 i < (F (raise y i hy)).1 i
  · exact arc_pos_iff.mpr ⟨y, hy, hup⟩
  · refine ih (h i - (y.1 i + 1)) (by omega) (raise y i hy) (by simp) ?_
    simp only [not_lt] at hup
    exact lt_of_le_of_lt hup hlt

/-- A negative in-arc forces a positive self-arc at its head. -/
theorem posSelf_of_negArc {F : Net h} (hF : Inflationary F) {j i : ι} (hneg : Arc F j i (-1)) :
    Arc F i i 1 := by
  obtain ⟨x, hj, hlt⟩ := arc_neg_iff.mp hneg
  exact posSelf_of_lt hF _ (raise x j hj) rfl (lt_of_lt_of_le hlt ((F x).2 i))

/-! ## The envelope law -/

/-- A declared envelope of allowed signed arcs. -/
abbrev Envelope (ι : Type*) := ι → ι → ℤˣ → Prop

/-- Every raw arc of the network is allowed by the envelope. -/
def Realizes (A : Envelope ι) (F : Net h) : Prop := ∀ j i s, Arc F j i s → A j i s

/-- No station with an allowed positive self-arc has an allowed negative cross in-arc. -/
def Safe (A : Envelope ι) : Prop := ∀ j i, j ≠ i → A j i (-1) → ¬A i i 1

theorem noCrossNegative_of_safe {A : Envelope ι} {F : Net h} (hF : Inflationary F)
    (hA : Safe A) (hR : Realizes A F) : NoCrossNegative F :=
  fun j i hji hneg => hA j i hji (hR _ _ _ hneg) (hR _ _ _ (posSelf_of_negArc hF hneg))

/-- Every inflationary realization of a safe envelope is fork-free from every seed. -/
theorem not_fork_of_safe [Fintype ι] [Nonempty ι] {A : Envelope ι} {F : Net h} (hF : Inflationary F)
    (hA : Safe A) (hR : Realizes A F) (s : Box h) : ¬Fork F s :=
  not_fork_of_noCrossNegative hF (noCrossNegative_of_safe hF hA hR) s

/-- The necessity carrier: station `i` targets its height while `j` is unset and holds its
value once `j` has risen; every other station targets its height. -/
def inhibit (h : ι → ℕ) (j i : ι) : Net h := fun x =>
  ⟨fun k => if k = i then (if x.1 j = 0 then h i else x.1 i) else h k, fun k => by
    by_cases hk : k = i
    · subst hk
      simp only [if_true]
      split_ifs
      · exact le_rfl
      · exact x.2 k
    · simp [hk]⟩

theorem inhibit_apply_head (h : ι → ℕ) (j i : ι) (x : Box h) :
    (inhibit h j i x).1 i = if x.1 j = 0 then h i else x.1 i := by simp [inhibit]

theorem inhibit_apply_ne (h : ι → ℕ) (j i : ι) (x : Box h) {k : ι} (hk : k ≠ i) :
    (inhibit h j i x).1 k = h k := by simp [inhibit, hk]

theorem inhibit_inflationary (h : ι → ℕ) (j i : ι) : Inflationary (inhibit h j i) := by
  intro x k
  by_cases hk : k = i
  · subst hk
    rw [inhibit_apply_head]
    split_ifs
    · exact x.2 k
    · exact le_rfl
  · rw [inhibit_apply_ne h j i x hk]; exact x.2 k

/-- The carrier's raw arcs are exactly the negative arc `j → i` and the positive self-arc
at `i`, so it realizes every envelope allowing those two. -/
theorem inhibit_realizes {A : Envelope ι} {j i : ι} (hji : j ≠ i) (hneg : A j i (-1))
    (hpos : A i i 1) : Realizes A (inhibit h j i) := by
  rintro l k s ⟨x, hl, hs⟩
  by_cases hk : k = i
  · subst hk
    by_cases hlj : l = j
    · subst hlj
      have e1 : (inhibit h l k (raise x l hl)).1 k = x.1 k := by
        rw [inhibit_apply_head, raise_apply_self, raise_apply_ne _ _ (Ne.symm hji)]
        simp
      rw [e1, inhibit_apply_head] at hs
      rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
      · exfalso
        split_ifs at hlt with hx
        · exact absurd hlt (not_lt.mpr (x.2 k))
        · exact lt_irrefl _ hlt
      · split_ifs at hlt with hx
        · exact hneg
        · exact absurd hlt (lt_irrefl _)
    · by_cases hli : l = k
      · subst hli
        have e1 : (inhibit h j l (raise x l hl)).1 l =
            if x.1 j = 0 then h l else x.1 l + 1 := by
          rw [inhibit_apply_head, raise_apply_self, raise_apply_ne _ _ (Ne.symm hlj)]
        rw [e1, inhibit_apply_head] at hs
        rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
        · split_ifs at hlt with hx
          · exact absurd hlt (lt_irrefl _)
          · exact hpos
        · exfalso
          split_ifs at hlt with hx
          · exact lt_irrefl _ hlt
          · omega
      · exfalso
        have e1 : (inhibit h j k (raise x l hl)).1 k = (inhibit h j k x).1 k := by
          rw [inhibit_apply_head, inhibit_apply_head, raise_apply_ne _ _ (Ne.symm hlj),
            raise_apply_ne _ _ (Ne.symm hli)]
        rw [e1] at hs
        rcases hs with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  · exfalso
    simp only [inhibit_apply_ne h j i _ hk] at hs
    rcases hs with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

/-- The state with coordinate `k` at its height and the others as in `x`. -/
def top (x : Box h) (k : ι) : Box h :=
  ⟨Function.update x.1 k (h k), fun l => by
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl]; exact x.2 l⟩

/-- A station that always targets its height reaches it from any state. -/
theorem reach_top {F : Net h} {k : ι} (hk : ∀ x, (F x).1 k = h k) :
    ∀ (d : ℕ) (x : Box h), h k - x.1 k = d → Reachable (unit F) x (top x k) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro x hd
  by_cases hx : x.1 k = h k
  · have : top x k = x := by
      apply Subtype.ext
      funext l
      by_cases hl : l = k
      · subst hl; simp [top, hx]
      · simp [top, hl]
    rw [this]
    exact Reachable.refl _ _
  · have hlt : x.1 k < h k := lt_of_le_of_ne (x.2 k) hx
    have hen : Enabled F x k := by rw [enabled_iff, hk]; exact hlt
    have hstep : Reachable (unit F) x (fire F x k hen) := by
      rw [← unit_of_enabled hen]
      exact (Reachable.refl _ _).step k
    have htop : top (fire F x k hen) k = top x k := by
      apply Subtype.ext
      funext l
      by_cases hl : l = k
      · subst hl; simp [top]
      · simp [top, fire, hl]
    rw [← htop]
    exact Reachable.trans' hstep (ih (h k - (x.1 k + 1)) (by simp only [fire] at *; omega) _ (by simp [fire]))

/-- The seed of the carrier: `i` and `j` unset, every other station at its height. -/
def seedIJ (h : ι → ℕ) (j i : ι) : Box h :=
  ⟨fun k => if k = i ∨ k = j then 0 else h k, fun k => by dsimp only; split_ifs <;> simp⟩

/-- Station `i` parked at `v`, every other station at its height. -/
def park (h : ι → ℕ) (i : ι) (v : ℕ) (hv : v ≤ h i) : Box h :=
  ⟨fun k => if k = i then v else h k, fun k => by
    dsimp only
    split_ifs with hk
    · subst hk; exact hv
    · exact le_rfl⟩

theorem inhibit_fixed_park (h : ι → ℕ) {j i : ι} (hji : j ≠ i) (hj : 0 < h j) (v : ℕ)
    (hv : v ≤ h i) : inhibit h j i (park h i v hv) = park h i v hv := by
  apply Subtype.ext
  funext k
  by_cases hk : k = i
  · subst hk
    rw [inhibit_apply_head]
    have : (park h k v hv).1 j = h j := by simp [park, hji]
    rw [this, if_neg (by omega)]
  · rw [inhibit_apply_ne h j i _ hk]; simp [park, hk]

/-- The carrier forks from its seed: raising `j` first parks `i` at zero, raising `i` first
parks it at one. -/
theorem inhibit_fork {j i : ι} (hji : j ≠ i) (hi : 0 < h i) (hj : 0 < h j) :
    Fork (inhibit h j i) (seedIJ h j i) := by
  have hkj : ∀ x, (inhibit h j i x).1 j = h j := fun x => inhibit_apply_ne h j i x hji
  refine ⟨park h i 0 (Nat.zero_le _), park h i 1 hi, ?_, ?_, inhibit_fixed_park h hji hj 0 _,
    inhibit_fixed_park h hji hj 1 _, ?_⟩
  · have := reach_top hkj _ (seedIJ h j i) rfl
    have e : top (seedIJ h j i) j = park h i 0 (Nat.zero_le _) := by
      apply Subtype.ext
      funext k
      by_cases hk : k = j
      · subst hk; simp [top, park, hji]
      · by_cases hki : k = i
        · subst hki; simp [top, park, seedIJ, hk]
        · simp [top, park, seedIJ, hk, hki]
    rwa [e] at this
  · have hen : Enabled (inhibit h j i) (seedIJ h j i) i := by
      rw [enabled_iff, inhibit_apply_head]
      simp [seedIJ, hi]
    have hstep : Reachable (unit (inhibit h j i)) (seedIJ h j i) (fire _ (seedIJ h j i) i hen) := by
      rw [← unit_of_enabled hen]
      exact (Reachable.refl _ _).step i
    have := reach_top hkj _ (fire _ (seedIJ h j i) i hen) rfl
    have e : top (fire (inhibit h j i) (seedIJ h j i) i hen) j = park h i 1 hi := by
      apply Subtype.ext
      funext k
      by_cases hk : k = j
      · subst hk; simp [top, park, hji]
      · by_cases hki : k = i
        · subst hki; simp [top, park, fire, seedIJ, hk]
        · simp [top, park, fire, seedIJ, hk, hki]
    rw [e] at this
    exact Reachable.trans' hstep this
  · intro heq
    have := congrArg (fun y : Box h => y.1 i) heq
    simp [park] at this

/-- The exact envelope law on active stations: every inflationary realization is fork-free
from every seed exactly when the envelope is safe. -/
theorem safe_iff [Fintype ι] [Nonempty ι] (A : Envelope ι) (hact : ∀ k, 0 < h k) :
    Safe A ↔ ∀ F : Net h, Inflationary F → Realizes A F → ∀ s, ¬Fork F s := by
  constructor
  · intro hA F hF hR s
    exact not_fork_of_safe hF hA hR s
  · intro hall j i hji hneg hpos
    exact hall (inhibit h j i) (inhibit_inflationary h j i) (inhibit_realizes hji hneg hpos) _
      (inhibit_fork hji (hact i) (hact j))

/-! ## The feedforward race: the even-negative rule refuted -/

/-- A global network on the box: a synchronous map that keeps the box. -/
def ofGlobal (G : SignedFeedback.Network ι) (hG : ∀ x, x ≤ h → G x ≤ h) : Net h :=
  fun x => ⟨G x.1, hG x.1 x.2⟩

/-- A box arc of the restriction is a raw arc of the global network. -/
theorem arc_ofGlobal {G : SignedFeedback.Network ι} (hG : ∀ x, x ≤ h → G x ≤ h) {j i : ι}
    {s : ℤˣ} (harc : Arc (ofGlobal G hG) j i s) : SignedFeedback.Arc G j i s := by
  obtain ⟨x, _, hs⟩ := harc
  exact ⟨x.1, hs⟩

/-- The race: station `0` targets one, station `1` targets one unless `0` has risen. -/
def raceGlobal : SignedFeedback.Network (Fin 2) :=
  fun x => ![1, max (x 1) (if x 0 = 0 then 1 else 0)]

theorem raceGlobal_box (x : Fin 2 → ℕ) (hx : x ≤ ![1, 1]) : raceGlobal x ≤ ![1, 1] := by
  intro k
  fin_cases k
  · simp [raceGlobal]
  · have := hx 1
    simp [raceGlobal] at this ⊢
    split_ifs <;> omega

/-- The race on the Boolean box. -/
def raceNet : Net ![1, 1] := ofGlobal raceGlobal raceGlobal_box

theorem raceNet_inflationary : Inflationary raceNet := by
  intro x k
  fin_cases k
  · have := x.2 0; simpa [raceNet, ofGlobal, raceGlobal] using this
  · simp [raceNet, ofGlobal, raceGlobal]

/-- Every raw arc of the race is the negative arc `0 → 1` or the positive self-arc at `1`. -/
theorem raceGlobal_arcs (j i : Fin 2) (s : ℤˣ) (harc : SignedFeedback.Arc raceGlobal j i s) :
    (j = 0 ∧ i = 1 ∧ s = -1) ∨ (j = 1 ∧ i = 1 ∧ s = 1) := by
  obtain ⟨x, hs⟩ := harc
  fin_cases j <;> fin_cases i <;>
    rcases hs with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩ <;>
    simp [raceGlobal, SignedFeedback.raise] at hlt ⊢

/-- The race has both arcs. -/
theorem raceGlobal_has_arcs :
    SignedFeedback.Arc raceGlobal 0 1 (-1) ∧ SignedFeedback.Arc raceGlobal 1 1 1 := by
  constructor
  · exact SignedFeedback.arc_neg_iff.mpr ⟨![0, 0], by simp [raceGlobal, SignedFeedback.raise]⟩
  · exact SignedFeedback.arc_pos_iff.mpr ⟨![1, 0], by simp [raceGlobal, SignedFeedback.raise]⟩

/-- Every circuit of the race's raw graph is all-positive: no negative arc lies on a
circuit. -/
theorem raceGlobal_circuits_positive (c : SignedFeedback.Circuit raceGlobal) (k : Fin c.n) :
    c.sign k = 1 := by
  have head : ∀ k, c.vert k = 1 := by
    intro k
    rcases raceGlobal_arcs _ _ _ (c.arc k) with ⟨_, hi, _⟩ | ⟨_, hi, _⟩ <;> exact hi
  rcases raceGlobal_arcs _ _ _ (c.arc k) with ⟨hj, _, _⟩ | ⟨_, _, hs⟩
  · exact absurd (head (finRotate c.n k)) (by rw [hj]; decide)
  · exact hs

/-- The race forks from the empty state under unit updates. -/
theorem raceNet_fork : Fork raceNet ⟨![0, 0], by intro k; fin_cases k <;> simp⟩ := by
  refine ⟨⟨![1, 0], by intro k; fin_cases k <;> simp⟩, ⟨![1, 1], by intro k; fin_cases k <;> simp⟩,
    ⟨[0], ?_⟩, ⟨[1, 0], ?_⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    funext k
    fin_cases k <;> simp [unit, fire, raise, raceNet, ofGlobal, raceGlobal, SignedFeedback.raise]
  · apply Subtype.ext
    funext k
    fin_cases k <;> simp [unit, fire, raise, raceNet, ofGlobal, raceGlobal, SignedFeedback.raise]
  · apply Subtype.ext
    funext k
    fin_cases k <;> simp [raceNet, ofGlobal, raceGlobal]
  · apply Subtype.ext
    funext k
    fin_cases k <;> simp [raceNet, ofGlobal, raceGlobal]
  · intro heq
    have := congrArg (fun y : Box ![1, 1] => y.1 1) heq
    simp at this

/-- The even-negative rule is refuted: an inflationary network whose every circuit is
all-positive forks. -/
theorem even_negative_rule_refuted :
    Inflationary raceNet ∧ (∀ c : SignedFeedback.Circuit raceGlobal, ∀ k, c.sign k = 1) ∧
      ∃ s, Fork raceNet s :=
  ⟨raceNet_inflationary, raceGlobal_circuits_positive, _, raceNet_fork⟩

/-! ## The jump carrier: the self-arc exclusion is load-bearing -/

/-- Two chains of heights two and one: station `0` targets one more than station `1` while
unset and holds its value once set; station `1` targets one. -/
def jumpNet : Net ![2, 1] := fun x =>
  ⟨![if x.1 0 = 0 then 1 + x.1 1 else x.1 0, 1], by
    intro k
    have h0 : x.1 0 ≤ 2 := by simpa using x.2 0
    have h1 : x.1 1 ≤ 1 := by simpa using x.2 1
    fin_cases k
    · simp; split_ifs <;> omega
    · simp⟩

theorem jumpNet_inflationary : Inflationary jumpNet := by
  intro x k
  have h1 : x.1 1 ≤ 1 := by simpa using x.2 1
  fin_cases k
  · simp [jumpNet]; split_ifs <;> omega
  · simpa [jumpNet] using h1

/-- The only negative arc of the jump carrier is the self-arc at `0`. -/
theorem jumpNet_noCrossNegative : NoCrossNegative jumpNet := by
  rintro j i hji ⟨x, hj, hs⟩
  fin_cases j <;> fin_cases i <;> simp at hji <;>
    rcases hs with ⟨h1, _⟩ | ⟨_, hlt⟩ <;>
    first
    | exact absurd h1 (by decide)
    | (simp [jumpNet] at hlt; split_ifs at hlt <;> omega)
    | simp [jumpNet] at hlt

theorem jumpNet_negSelf : Arc jumpNet 0 0 (-1) := by
  refine arc_neg_iff.mpr ⟨⟨![0, 1], by intro k; fin_cases k <;> simp⟩, by simp, ?_⟩
  simp [jumpNet]

/-- Under unit updates the jump carrier never forks: the sound rule applies. -/
theorem jumpNet_unit_forkFree (s : Box ![2, 1]) : ¬Fork jumpNet s :=
  not_fork_of_noCrossNegative jumpNet_inflationary jumpNet_noCrossNegative s

/-- Under jumps the carrier reaches two distinct fixed points from the empty state: it is
not determinate. -/
theorem jumpNet_jump_not_determinate :
    ¬Determinate (jump jumpNet) ⟨![0, 0], by intro k; fin_cases k <;> simp⟩ := by
  intro hdet
  have e1 : stepWord (jump jumpNet) [0, 1] ⟨![0, 0], by intro k; fin_cases k <;> simp⟩ =
      ⟨![1, 1], by intro k; fin_cases k <;> simp⟩ := by
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [jump, jumpNet]
  have e2 : stepWord (jump jumpNet) [1, 0] ⟨![0, 0], by intro k; fin_cases k <;> simp⟩ =
      ⟨![2, 1], by intro k; fin_cases k <;> simp⟩ := by
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [jump, jumpNet]
  have f1 : CommonFixed (jump jumpNet) ⟨![1, 1], by intro k; fin_cases k <;> simp⟩ := by
    rw [commonFixed_jump_iff]
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [jumpNet]
  have f2 : CommonFixed (jump jumpNet) ⟨![2, 1], by intro k; fin_cases k <;> simp⟩ := by
    rw [commonFixed_jump_iff]
    apply Subtype.ext
    funext k
    fin_cases k <;> simp [jumpNet]
  have := SignedFeedback.Determinate.eq_of_reachable hdet f1 ⟨[0, 1], e1⟩ f2 ⟨[1, 0], e2⟩
  have := congrArg (fun y : Box ![2, 1] => y.1 0) this
  simp at this

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.SignedEnvelope.raise_apply_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raise_apply_self

/-- info: 'MinervaOrder.SignedEnvelope.raise_apply_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raise_apply_ne

/-- info: 'MinervaOrder.SignedEnvelope.enabled_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.enabled_iff

/-- info: 'MinervaOrder.SignedEnvelope.raise_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raise_val

/-- info: 'MinervaOrder.SignedEnvelope.le_raise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.le_raise

/-- info: 'MinervaOrder.SignedEnvelope.raise_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raise_ne

/-- info: 'MinervaOrder.SignedEnvelope.raise_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raise_comm

/-- info: 'MinervaOrder.SignedEnvelope.Enabled.lt_height' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.Enabled.lt_height

/-- info: 'MinervaOrder.SignedEnvelope.unit_of_enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.unit_of_enabled

/-- info: 'MinervaOrder.SignedEnvelope.unit_of_not_enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.unit_of_not_enabled

/-- info: 'MinervaOrder.SignedEnvelope.le_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.le_unit

/-- info: 'MinervaOrder.SignedEnvelope.unit_ne_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.unit_ne_iff

/-- info: 'MinervaOrder.SignedEnvelope.step_unit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.step_unit_iff

/-- info: 'MinervaOrder.SignedEnvelope.le_jump' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.le_jump

/-- info: 'MinervaOrder.SignedEnvelope.commonFixed_unit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.commonFixed_unit_iff

/-- info: 'MinervaOrder.SignedEnvelope.commonFixed_jump_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.commonFixed_jump_iff

/-- info: 'MinervaOrder.SignedEnvelope.jump_eq_unit_of_boolean' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jump_eq_unit_of_boolean

/-- info: 'MinervaOrder.SignedEnvelope.unit_inflationaryOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.unit_inflationaryOn

/-- info: 'MinervaOrder.SignedEnvelope.Reachable.trans'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.Reachable.trans'

/-- info: 'MinervaOrder.SignedEnvelope.not_fork_iff_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.not_fork_iff_determinate

/-- info: 'MinervaOrder.SignedEnvelope.not_fork_iff_localConfluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.not_fork_iff_localConfluent

/-- info: 'MinervaOrder.SignedEnvelope.diamond' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.diamond

/-- info: 'MinervaOrder.SignedEnvelope.localConfluent_of_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.localConfluent_of_persistent

/-- info: 'MinervaOrder.SignedEnvelope.not_fork_of_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.not_fork_of_persistent

/-- info: 'MinervaOrder.SignedEnvelope.fork_disabling_peak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.fork_disabling_peak

/-- info: 'MinervaOrder.SignedEnvelope.arc_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.arc_pos_iff

/-- info: 'MinervaOrder.SignedEnvelope.arc_neg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.arc_neg_iff

/-- info: 'MinervaOrder.SignedEnvelope.fork_negArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.fork_negArc

/-- info: 'MinervaOrder.SignedEnvelope.mono_of_no_negArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.mono_of_no_negArc

/-- info: 'MinervaOrder.SignedEnvelope.crossMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.crossMono

/-- info: 'MinervaOrder.SignedEnvelope.fullMono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.fullMono

/-- info: 'MinervaOrder.SignedEnvelope.unit_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.unit_mono

/-- info: 'MinervaOrder.SignedEnvelope.jump_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jump_mono

/-- info: 'MinervaOrder.SignedEnvelope.leastClosure_of_noCrossNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.leastClosure_of_noCrossNegative

/-- info: 'MinervaOrder.SignedEnvelope.leastClosure_jump_of_noNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.leastClosure_jump_of_noNegative

/-- info: 'MinervaOrder.SignedEnvelope.LeastClosure.determinate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.LeastClosure.determinate

/-- info: 'MinervaOrder.SignedEnvelope.not_fork_of_noCrossNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.not_fork_of_noCrossNegative

/-- info: 'MinervaOrder.SignedEnvelope.posSelf_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.posSelf_of_lt

/-- info: 'MinervaOrder.SignedEnvelope.posSelf_of_negArc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.posSelf_of_negArc

/-- info: 'MinervaOrder.SignedEnvelope.noCrossNegative_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.noCrossNegative_of_safe

/-- info: 'MinervaOrder.SignedEnvelope.not_fork_of_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.not_fork_of_safe

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_apply_head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_apply_head

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_apply_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_apply_ne

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_inflationary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_inflationary

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_realizes

/-- info: 'MinervaOrder.SignedEnvelope.reach_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.reach_top

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_fixed_park' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_fixed_park

/-- info: 'MinervaOrder.SignedEnvelope.inhibit_fork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.inhibit_fork

/-- info: 'MinervaOrder.SignedEnvelope.safe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.safe_iff

/-- info: 'MinervaOrder.SignedEnvelope.arc_ofGlobal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.arc_ofGlobal

/-- info: 'MinervaOrder.SignedEnvelope.raceGlobal_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceGlobal_box

/-- info: 'MinervaOrder.SignedEnvelope.raceNet_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceNet_inflationary

/-- info: 'MinervaOrder.SignedEnvelope.raceGlobal_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceGlobal_arcs

/-- info: 'MinervaOrder.SignedEnvelope.raceGlobal_has_arcs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceGlobal_has_arcs

/-- info: 'MinervaOrder.SignedEnvelope.raceGlobal_circuits_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceGlobal_circuits_positive

/-- info: 'MinervaOrder.SignedEnvelope.raceNet_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.raceNet_fork

/-- info: 'MinervaOrder.SignedEnvelope.even_negative_rule_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.even_negative_rule_refuted

/-- info: 'MinervaOrder.SignedEnvelope.jumpNet_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jumpNet_inflationary

/-- info: 'MinervaOrder.SignedEnvelope.jumpNet_noCrossNegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jumpNet_noCrossNegative

/-- info: 'MinervaOrder.SignedEnvelope.jumpNet_negSelf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jumpNet_negSelf

/-- info: 'MinervaOrder.SignedEnvelope.jumpNet_unit_forkFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jumpNet_unit_forkFree

/-- info: 'MinervaOrder.SignedEnvelope.jumpNet_jump_not_determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.SignedEnvelope.jumpNet_jump_not_determinate
end MinervaOrder.SignedEnvelope
