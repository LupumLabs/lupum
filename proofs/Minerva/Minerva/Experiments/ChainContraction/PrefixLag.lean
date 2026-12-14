import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Order.Basic

/-!
The two-prefix scan for a common-cut star. The lag counts distinct endpoint
occurrences, including copies on different leaves. Its paths describe only
the two-prefix grid.
-/

namespace Minerva.Experiments.ChainContraction.PrefixLag

abbrev Point := ℕ × ℕ

/-- The left prefix at `x` is `[0,x.1)`; the right prefix is `(cut,x.2]`. -/
structure Grid where
  cut : ℕ
  limit : ℕ
  cut_le_limit : cut ≤ limit

def Grid.start (g : Grid) : Point := (0, g.cut)
def Grid.finish (g : Grid) : Point := (g.cut + 1, g.limit)

theorem Grid.start_le_finish (g : Grid) : g.start ≤ g.finish :=
  ⟨Nat.zero_le _, g.cut_le_limit⟩

/-- For an endpoint pair `p`, its compatible center positions are `[p.1,p.2]`. -/
def Grid.Valid (g : Grid) (p : Point) : Prop :=
  p.1 ≤ g.cut ∧ g.cut ≤ p.2 ∧ p.2 ≤ g.limit

def Edge (p : Point) (s : ℕ) : Prop := s < p.1 ∨ p.2 < s

/-- Two original center gaps witness the two colors in the rectangle of one type. -/
def Mixed (p : Point) (inPrefix : ℕ → Prop) : Prop :=
  (∃ s, inPrefix s ∧ Edge p s) ∧ (∃ s, inPrefix s ∧ ¬ Edge p s)

theorem mixed_left_iff {g : Grid} {p : Point} {a : ℕ}
    (hp : g.Valid p) (ha : a ≤ g.cut + 1) :
    Mixed p (· < a) ↔ 0 < p.1 ∧ p.1 < a := by
  obtain ⟨hl, hu, _⟩ := hp
  constructor
  · rintro ⟨⟨s, hs, he⟩, ⟨t, ht, hn⟩⟩
    simp only [Edge] at he hn
    omega
  · rintro ⟨hl', ha'⟩
    exact ⟨⟨0, by omega, Or.inl hl'⟩,
      ⟨p.1, ha', by simp only [Edge]; omega⟩⟩

theorem mixed_right_iff {g : Grid} {p : Point} {b : ℕ} (hp : g.Valid p) :
    Mixed p (fun s => g.cut < s ∧ s ≤ b) ↔ g.cut < p.2 ∧ p.2 < b := by
  obtain ⟨hl, hu, _⟩ := hp
  constructor
  · rintro ⟨⟨s, ⟨hs, hsb⟩, he⟩, ⟨t, ⟨ht, htb⟩, hn⟩⟩
    simp only [Edge] at he hn
    omega
  · rintro ⟨hu', hb'⟩
    exact ⟨⟨b, ⟨by omega, le_rfl⟩, Or.inr hb'⟩,
      ⟨p.2, ⟨hu', le_of_lt hb'⟩, by simp only [Edge]; omega⟩⟩

/-- The strict endpoint tests for lag. On valid inputs lag means both unready and mixed. -/
def Lags (c : ℕ) (p x : Point) : Prop :=
  (0 < p.1 ∧ p.1 < x.1 ∧ x.2 < p.2) ∨ (x.1 < p.1 ∧ c < p.2 ∧ p.2 < x.2)

instance (c : ℕ) (p x : Point) : Decidable (Lags c p x) := by
  unfold Lags
  infer_instance

theorem lags_iff_unready_and_mixed {g : Grid} {p x : Point}
    (hp : g.Valid p) (hx : x ≤ g.finish) :
    Lags g.cut p x ↔ ¬ p ≤ x ∧
      (Mixed p (· < x.1) ∨ Mixed p (fun s => g.cut < s ∧ s ≤ x.2)) := by
  rw [mixed_left_iff hp hx.1, mixed_right_iff hp]
  simp only [Lags, Prod.le_def]
  omega

/-- A unit step advances exactly one of the two center prefixes by one position. -/
def UnitStep (x y : Point) : Prop :=
  (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1)

theorem UnitStep.mono {x y : Point} (h : UnitStep x y) : x ≤ y := by
  simp only [UnitStep, Prod.le_def] at *
  omega

/-- A path checks its state predicate at every vertex, including both endpoints. -/
inductive UnitPath (good : Point → Prop) : Point → Point → Prop
  | nil {x} : good x → UnitPath good x x
  | cons {x y z} : good x → UnitStep x y → UnitPath good y z → UnitPath good x z

namespace UnitPath

variable {good other : Point → Prop} {x y z : Point}

theorem first (h : UnitPath good x y) : good x := by
  cases h with
  | nil hx => exact hx
  | cons hx _ _ => exact hx

theorem mono (h : UnitPath good x y) : x ≤ y := by
  induction h with
  | nil => exact le_rfl
  | cons _ hs _ ih => exact hs.mono.trans ih

theorem trans (hxy : UnitPath good x y) (hyz : UnitPath good y z) : UnitPath good x z := by
  induction hxy with
  | nil => exact hyz
  | cons hx hs _ ih => exact .cons hx hs (ih hyz)

theorem mapBetween (h : UnitPath good x y)
    (map : ∀ v, x ≤ v → v ≤ y → good v → other v) : UnitPath other x y := by
  induction h with
  | nil hx => exact .nil (map _ le_rfl le_rfl hx)
  | cons hx hs tail ih =>
    exact .cons (map _ le_rfl (hs.mono.trans tail.mono) hx) hs
      (ih fun v hv hy => map v (hs.mono.trans hv) hy)

/-- If all points of the rectangle are good, a unit path can cross it. -/
theorem of_rectangle (hxy : x ≤ y) (hgood : ∀ v, x ≤ v → v ≤ y → good v) :
    UnitPath good x y := by
  generalize he : y.1 + y.2 - (x.1 + x.2) = d
  induction d generalizing x with
  | zero =>
    rcases hxy with ⟨h1, h2⟩
    have h : x = y := Prod.ext (by omega) (by omega)
    subst x
    exact .nil (hgood _ le_rfl le_rfl)
  | succ d ih =>
    rcases hxy with ⟨h1, h2⟩
    by_cases hleft : x.1 < y.1
    · let x' : Point := (x.1 + 1, x.2)
      have hs : UnitStep x x' := Or.inl ⟨rfl, rfl⟩
      have hnext : x' ≤ y := ⟨by dsimp [x']; omega, h2⟩
      refine .cons (hgood _ le_rfl ⟨h1, h2⟩) hs (ih hnext ?_ ?_)
      · exact fun v hv hy => hgood v (hs.mono.trans hv) hy
      · dsimp [x']; omega
    · let x' : Point := (x.1, x.2 + 1)
      have hs : UnitStep x x' := Or.inr ⟨rfl, rfl⟩
      have hnext : x' ≤ y := ⟨h1, by dsimp [x']; omega⟩
      refine .cons (hgood _ le_rfl ⟨h1, h2⟩) hs (ih hnext ?_ ?_)
      · exact fun v hv hy => hgood v (hs.mono.trans hv) hy
      · dsimp [x']; omega

/-- Leaving an open southwest rectangle first reaches exactly one of its two sides. -/
theorem first_crossing {a b : ℕ} (h : UnitPath good x y)
    (hx : x.1 < a ∧ x.2 < b) (hy : a ≤ y.1 ∨ b ≤ y.2) :
    ∃ v, good v ∧ ((v.1 = a ∧ v.2 < b) ∨ (v.1 < a ∧ v.2 = b)) := by
  induction h with
  | nil => omega
  | @cons x x' y _ hs tail ih =>
    by_cases h' : x'.1 < a ∧ x'.2 < b
    · exact ih h' hy
    · refine ⟨x', tail.first, ?_⟩
      clear ih tail hy
      simp only [UnitStep] at hs
      omega

end UnitPath

variable {ι : Type*} {T : Finset ι} {ends : ι → Point} {g : Grid}

/-- Distinct identifiers in `T` count separately even if their endpoint values agree. -/
def lag (T : Finset ι) (ends : ι → Point) (c : ℕ) (x : Point) : ℕ :=
  (T.filter fun i => Lags c (ends i) x).card

theorem lag_le_card (T : Finset ι) (ends : ι → Point) (c : ℕ) (x : Point) :
    lag T ends c x ≤ T.card :=
  Finset.card_filter_le _ _

/-- An upper bound on the lag that a complete two-prefix path actually attains. -/
def Feasible (g : Grid) (T : Finset ι) (ends : ι → Point) (cap : ℕ) : Prop :=
  UnitPath (fun x => lag T ends g.cut x ≤ cap) g.start g.finish

/-- A quantitative obstruction applicable to every path in the two-prefix grid. -/
theorem first_crossing_lower_bound {A B : Finset ι} {a b cap : ℕ}
    (hA : A ⊆ T) (hB : B ⊆ T)
    (ha : ∀ i ∈ A, 0 < (ends i).1 ∧ (ends i).1 < a ∧ b ≤ (ends i).2)
    (hb : ∀ i ∈ B, a ≤ (ends i).1 ∧ g.cut < (ends i).2 ∧ (ends i).2 < b)
    (hs : g.start.1 < a ∧ g.start.2 < b) (hf : a ≤ g.finish.1 ∨ b ≤ g.finish.2)
    (path : Feasible g T ends cap) : min A.card B.card ≤ cap := by
  obtain ⟨v, hv, hside⟩ := UnitPath.first_crossing path hs hf
  rcases hside with ⟨hva, hvb⟩ | ⟨hva, hvb⟩
  · have hsub : A ⊆ T.filter (fun i => Lags g.cut (ends i) v) := by
      intro i hi
      obtain ⟨h1, h2, h3⟩ := ha i hi
      exact Finset.mem_filter.mpr ⟨hA hi, Or.inl ⟨h1, by omega, by omega⟩⟩
    exact (min_le_left _ _).trans ((Finset.card_le_card hsub).trans hv)
  · have hsub : B ⊆ T.filter (fun i => Lags g.cut (ends i) v) := by
      intro i hi
      obtain ⟨h1, h2, h3⟩ := hb i hi
      exact Finset.mem_filter.mpr ⟨hB hi, Or.inr ⟨by omega, h2, by omega⟩⟩
    exact (min_le_right _ _).trans ((Finset.card_le_card hsub).trans hv)


/-- On a grid path the right coordinate is at least the cut. There a lower endpoint of zero
or an upper endpoint at the cut cannot lag. -/
def Essential (c : ℕ) (p : Point) : Prop := 0 < p.1 ∧ c < p.2

instance (c : ℕ) (p : Point) : Decidable (Essential c p) := by
  unfold Essential
  infer_instance

def EndpointChain (T : Finset ι) (ends : ι → Point) (c : ℕ) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, Essential c (ends i) → Essential c (ends j) →
    ends i ≤ ends j ∨ ends j ≤ ends i

private theorem lags_essential {c : ℕ} {p x : Point} (hx : c ≤ x.2) (h : Lags c p x) :
    Essential c p := by
  simp only [Lags, Essential] at *
  omega

private theorem not_lags_of_comparable {c : ℕ} {p x : Point} (h : p ≤ x ∨ x ≤ p) :
    ¬ Lags c p x := by
  simp only [Prod.le_def, Lags] at *
  omega

private theorem path_of_chain (S : Finset Point) {x y : Point}
    (hxy : x ≤ y)
    (hchain : ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p)
    (hbounds : ∀ p ∈ S, x ≤ p ∧ p ≤ y) :
    UnitPath (fun v => ∀ p ∈ S, p ≤ v ∨ v ≤ p) x y := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨p, hp, hmin⟩ := S.exists_min_image (fun v => v.1 + v.2) hS
      have hleast : ∀ q ∈ S, p ≤ q := by
        intro q hq
        rcases hchain p hp q hq with hpq | ⟨h1, h2⟩
        · exact hpq
        · have hsum := hmin q hq
          change p.1 + p.2 ≤ q.1 + q.2 at hsum
          exact ⟨by omega, by omega⟩
      have hfirst : UnitPath (fun v => ∀ q ∈ S, q ≤ v ∨ v ≤ q) x p :=
        UnitPath.of_rectangle (hbounds p hp).1
          (fun _ _ hvp q hq => Or.inr (hvp.trans (hleast q hq)))
      have hsmaller : S.erase p ⊂ S := Finset.erase_ssubset hp
      have hnext := ih (S.erase p) hsmaller (hbounds p hp).2
        (fun q hq r hr => hchain q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr))
        (fun q hq => ⟨hleast q (Finset.mem_of_mem_erase hq), (hbounds q (Finset.mem_of_mem_erase hq)).2⟩)
      refine hfirst.trans (hnext.mapBetween ?_)
      intro v hpv _ hqv q hq
      by_cases he : q = p
      · exact Or.inl (he ▸ hpv)
      · exact hqv q (Finset.mem_erase.mpr ⟨he, hq⟩)
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      exact UnitPath.of_rectangle hxy (by simp [he])

private theorem inversion_excludes_zero (path : Feasible g T ends 0) {i j : ι}
    (hi : i ∈ T) (hj : j ∈ T) (hcut : (ends i).1 ≤ g.cut)
    (ei : Essential g.cut (ends i)) (ej : Essential g.cut (ends j))
    (hl : (ends i).1 < (ends j).1) (hu : (ends j).2 < (ends i).2) : False := by
  classical
  have h := first_crossing_lower_bound (A := {i}) (B := {j})
    (a := (ends i).1 + 1) (b := (ends j).2 + 1)
    (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj)
    (by simpa only [Finset.mem_singleton, forall_eq] using
      ⟨ei.1, Nat.lt_succ_self _, Nat.succ_le_of_lt hu⟩)
    (by simpa only [Finset.mem_singleton, forall_eq] using
      ⟨Nat.succ_le_of_lt hl, ej.2, Nat.lt_succ_self _⟩)
    ⟨Nat.zero_lt_succ _, Nat.lt_succ_of_le (le_of_lt ej.2)⟩
    (Or.inl (Nat.succ_le_succ hcut)) path
  simp at h

/-- For valid endpoints, a zero-lag path exists exactly when the essential pairs form a chain. -/
theorem feasible_zero_iff (valid : ∀ i ∈ T, g.Valid (ends i)) :
    Feasible g T ends 0 ↔ EndpointChain T ends g.cut := by
  constructor
  · intro path i hi j hj ei ej
    by_contra h
    have hinv : ((ends i).1 < (ends j).1 ∧ (ends j).2 < (ends i).2) ∨
        ((ends j).1 < (ends i).1 ∧ (ends i).2 < (ends j).2) := by
      simp only [Prod.le_def] at h
      omega
    rcases hinv with ⟨hl, hu⟩ | ⟨hl, hu⟩
    · exact inversion_excludes_zero path hi hj (valid i hi).1 ei ej hl hu
    · exact inversion_excludes_zero path hj hi (valid j hj).1 ej ei hl hu
  · intro hchain
    let S := (T.filter fun i => Essential g.cut (ends i)).image ends
    have memS (p : Point) : p ∈ S ↔ ∃ i ∈ T, Essential g.cut (ends i) ∧ ends i = p := by
      constructor
      · intro h
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hi, hei⟩ := Finset.mem_filter.mp hi
        exact ⟨i, hi, hei, rfl⟩
      · rintro ⟨i, hi, hei, rfl⟩
        exact Finset.mem_image_of_mem ends (Finset.mem_filter.mpr ⟨hi, hei⟩)
    have hS : ∀ p ∈ S, ∀ q ∈ S, p ≤ q ∨ q ≤ p := by
      intro p hp q hq
      obtain ⟨i, hi, ei, rfl⟩ := (memS p).mp hp
      obtain ⟨j, hj, ej, rfl⟩ := (memS q).mp hq
      exact hchain i hi j hj ei ej
    have hb : ∀ p ∈ S, g.start ≤ p ∧ p ≤ g.finish := by
      intro p hp
      obtain ⟨i, hi, _, rfl⟩ := (memS p).mp hp
      obtain ⟨hl, hc, hu⟩ := valid i hi
      exact ⟨⟨Nat.zero_le _, hc⟩, ⟨hl.trans (Nat.le_succ _), hu⟩⟩
    refine (path_of_chain S g.start_le_finish hS hb).mapBetween ?_
    intro v hsv _ hcomp
    have hempty : T.filter (fun i => Lags g.cut (ends i) v) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hiT, hilag⟩ := Finset.mem_filter.mp hi
      have hei := lags_essential hsv.2 hilag
      have hiS := (memS (ends i)).mpr ⟨i, hiT, hei, rfl⟩
      exact not_lags_of_comparable (hcomp (ends i) hiS) hilag
    simp [lag, hempty]

theorem feasible_card (g : Grid) (T : Finset ι) (ends : ι → Point) :
    Feasible g T ends T.card :=
  UnitPath.of_rectangle g.start_le_finish (fun v _ _ => lag_le_card T ends g.cut v)

/-- The minimum bottleneck over all monotone unit paths in this grid. -/
noncomputable def bottleneck (g : Grid) (T : Finset ι) (ends : ι → Point) : ℕ := by
  classical
  exact Nat.find ⟨T.card, feasible_card g T ends⟩

theorem bottleneck_feasible (g : Grid) (T : Finset ι) (ends : ι → Point) :
    Feasible g T ends (bottleneck g T ends) := by
  classical
  exact Nat.find_spec ⟨T.card, feasible_card g T ends⟩

theorem bottleneck_le_iff {cap : ℕ} : bottleneck g T ends ≤ cap ↔ Feasible g T ends cap := by
  constructor
  · intro h
    exact (bottleneck_feasible g T ends).mapBetween (fun _ _ _ hv => hv.trans h)
  · intro h
    classical
    exact Nat.find_min' ⟨T.card, feasible_card g T ends⟩ h

theorem bottleneck_eq_zero_iff (valid : ∀ i ∈ T, g.Valid (ends i)) :
    bottleneck g T ends = 0 ↔ EndpointChain T ends g.cut := by
  rw [← Nat.le_zero, bottleneck_le_iff, feasible_zero_iff valid]

/-- Test alignment of the essential endpoint pairs. Given `Grid.Valid` for all occurrences,
`zeroLag_correct` identifies success with a zero-lag path on that grid. -/
def zeroLag (T : Finset ι) (ends : ι → Point) (c : ℕ) : Bool :=
  decide (((T ×ˢ T).filter fun ij =>
    Essential c (ends ij.1) ∧ Essential c (ends ij.2) ∧
      ¬ (ends ij.1 ≤ ends ij.2 ∨ ends ij.2 ≤ ends ij.1)).card = 0)

theorem zeroLag_correct (valid : ∀ i ∈ T, g.Valid (ends i)) :
    zeroLag T ends g.cut = true ↔ Feasible g T ends 0 := by
  rw [feasible_zero_iff valid]
  simp only [zeroLag, decide_eq_true_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi j hj ei ej
    by_contra hinv
    exact h (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, ei, ej, hinv⟩)
  · rintro h ⟨i, j⟩ hij
    obtain ⟨hmem, ei, ej, hinv⟩ := Finset.mem_filter.mp hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hmem
    exact hinv (h i hi j hj ei ej)

/-- Upper-only and lower-only thresholds may coexist on the same star. -/
theorem feasible_zero_of_default_endpoints (valid : ∀ i ∈ T, g.Valid (ends i))
    (defaults : ∀ i ∈ T, (ends i).1 = 0 ∨ (ends i).2 = g.limit) :
    Feasible g T ends 0 := by
  apply (feasible_zero_iff valid).mpr
  intro i hi j hj ei ej
  have hu (s : ι) (hs : s ∈ T) (es : Essential g.cut (ends s)) : (ends s).2 = g.limit :=
    (defaults s hs).resolve_left (Nat.ne_of_gt es.1)
  rcases le_total (ends i).1 (ends j).1 with h | h
  · exact Or.inl ⟨h, by rw [hu i hi ei, hu j hj ej]⟩
  · exact Or.inr ⟨h, by rw [hu i hi ei, hu j hj ej]⟩

end Minerva.Experiments.ChainContraction.PrefixLag

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.lags_iff_unready_and_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.lags_iff_unready_and_mixed

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.first_crossing_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.first_crossing_lower_bound

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.bottleneck_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.bottleneck_eq_zero_iff

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.zeroLag_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.zeroLag_correct

/--
info: 'Minerva.Experiments.ChainContraction.PrefixLag.feasible_zero_of_default_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Minerva.Experiments.ChainContraction.PrefixLag.feasible_zero_of_default_endpoints
