import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice

/-!
# Width-two exactness for two-counter backward bases

The model is the source: `n` controls, an ordered edge list and seed lists.
An edge `e : v → w` moves `(v, x)` to `(w, x - a + b)` exactly when `a ≤ x`.
A marking wins when some finite enabled path reaches a marking that covers an
actual seed of its control. The empty path is allowed.

This file proves the exactness kernel of the report: the normalization identity
(Theorem C), the box geometry of normalized losing sets at width-two controls, and
the exactness of finite box derivations when the forward cone of the query is
width two (Theorem D). It gives no algorithm, no bit-cost bound and no checker.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis

/-- An edge with guard-consume vector `a` and produce vector `b`. -/
structure Edge (n : Nat) where
  src : Fin n
  dst : Fin n
  a : Nat × Nat
  b : Nat × Nat

/-- A finite two-counter source. Edge identities stay in list order. -/
structure Source where
  n : Nat
  edges : List (Edge n)
  seeds : Fin n → List (Nat × Nat)

variable (S : Source)

/-- One enabled edge activation. -/
def Step (c d : Fin S.n × (Nat × Nat)) : Prop :=
  ∃ e ∈ S.edges, e.src = c.1 ∧ e.a ≤ c.2 ∧ d = (e.dst, c.2 - e.a + e.b)

/-- The marking covers an actual seed of its control. -/
def Covers (v : Fin S.n) (x : Nat × Nat) : Prop :=
  ∃ s ∈ S.seeds v, s ≤ x

/-- Some finite enabled path reaches a covering marking. -/
def Win (v : Fin S.n) (x : Nat × Nat) : Prop :=
  ∃ d, Relation.ReflTransGen (Step S) (v, x) d ∧ Covers S d.1 d.2

def WinSet (v : Fin S.n) : Set (Nat × Nat) := {x | Win S v x}

def Lose (v : Fin S.n) : Set (Nat × Nat) := {x | ¬ Win S v x}

def Coreachable (v : Fin S.n) : Prop := ∃ x, Win S v x

/-- At most two generators. The statement uses no cardinality and no Dickson lemma. -/
def W2At (v : Fin S.n) : Prop :=
  WinSet S v = ∅ ∨ (∃ p, WinSet S v = Set.Ici p) ∨
    (∃ p q, WinSet S v = Set.Ici p ∪ Set.Ici q)

/-- The edge graph, without guards. -/
def EdgeRel (v w : Fin S.n) : Prop := ∃ e ∈ S.edges, e.src = v ∧ e.dst = w

def Reach (r v : Fin S.n) : Prop := Relation.ReflTransGen (EdgeRel S) r v

def MaxClosed (T : Set (Nat × Nat)) : Prop := ∀ x ∈ T, ∀ y ∈ T, x ⊔ y ∈ T

/-! ## Monotonicity -/

/-- A larger marking enables the same edge and stays larger after it. -/
theorem step_lift {c d : Fin S.n × (Nat × Nat)} (h : Step S c d) {x : Nat × Nat}
    (le : c.2 ≤ x) : ∃ y, Step S (c.1, x) (d.1, y) ∧ d.2 ≤ y := by
  obtain ⟨e, mem, src, guard, rfl⟩ := h
  refine ⟨x - e.a + e.b, ⟨e, mem, src, le_trans guard le, rfl⟩, ?_⟩
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

theorem path_lift {c d : Fin S.n × (Nat × Nat)} (h : Relation.ReflTransGen (Step S) c d)
    {x : Nat × Nat} (le : c.2 ≤ x) :
    ∃ y, Relation.ReflTransGen (Step S) (c.1, x) (d.1, y) ∧ d.2 ≤ y := by
  induction h with
  | refl => exact ⟨x, .refl, le⟩
  | tail _ step ih =>
    obtain ⟨y, path, below⟩ := ih
    obtain ⟨y', step', below'⟩ := step_lift S step below
    exact ⟨y', path.tail step', below'⟩

theorem win_mono {v : Fin S.n} {x y : Nat × Nat} (h : Win S v x) (le : x ≤ y) : Win S v y := by
  obtain ⟨d, path, s, mem, below⟩ := h
  obtain ⟨y', path', above⟩ := path_lift S path (x := y) le
  exact ⟨(d.1, y'), path', s, mem, le_trans below above⟩

theorem isUpperSet_winSet (v : Fin S.n) : IsUpperSet (WinSet S v) :=
  fun _ _ le h => win_mono S h le

theorem win_of_covers {v : Fin S.n} {x : Nat × Nat} (h : Covers S v x) : Win S v x :=
  ⟨(v, x), .refl, h⟩

theorem win_of_step {c d : Fin S.n × (Nat × Nat)} (h : Step S c d) (w : Win S d.1 d.2) :
    Win S c.1 c.2 := by
  obtain ⟨f, path, cover⟩ := w
  exact ⟨f, Relation.ReflTransGen.head h path, cover⟩

theorem win_of_path {c d : Fin S.n × (Nat × Nat)} (h : Relation.ReflTransGen (Step S) c d)
    (cover : Covers S d.1 d.2) : Win S c.1 c.2 :=
  ⟨d, h, cover⟩

/-- Without edges only the empty path exists. -/
theorem win_nil (h : S.edges = []) (v : Fin S.n) (x : Nat × Nat) :
    Win S v x ↔ Covers S v x := by
  constructor
  · rintro ⟨d, path, cover⟩
    rcases path.cases_head with same | ⟨_, ⟨e, mem, _⟩, _⟩
    · subst same; exact cover
    · rw [h] at mem; cases mem
  · exact win_of_covers S

/-! ## Normalization (Theorem C) -/

/-- Truncated form of `h = max 0 (max (a - l v) (-g))`, `g = l v - a + b - l w`. -/
def normConsume {n : Nat} (l : Fin n → Nat × Nat) (e : Edge n) : Nat × Nat :=
  (e.a - l e.src) ⊔ ((l e.dst + e.a) - (l e.src + e.b))

/-- Truncated form of `h + g`. The value is never truncated. -/
def normProduce {n : Nat} (l : Fin n → Nat × Nat) (e : Edge n) : Nat × Nat :=
  (normConsume l e + l e.src + e.b) - (e.a + l e.dst)

def normEdge {n : Nat} (l : Fin n → Nat × Nat) (e : Edge n) : Edge n :=
  ⟨e.src, e.dst, normConsume l e, normProduce l e⟩

/-- Same controls and edge order; seeds become `max 0 (s - l v)`. -/
def normalize (l : Fin S.n → Nat × Nat) : Source :=
  ⟨S.n, S.edges.map (normEdge l), fun v => (S.seeds v).map (· - l v)⟩

/-- The truncated consume is the integer formula of the report. -/
theorem normConsume_int {n : Nat} (l : Fin n → Nat × Nat) (e : Edge n) :
    ((normConsume l e).1 : Int) =
        max 0 (max ((e.a.1 : Int) - (l e.src).1)
          (-((l e.src).1 - e.a.1 + e.b.1 - (l e.dst).1))) ∧
      ((normConsume l e).2 : Int) =
        max 0 (max ((e.a.2 : Int) - (l e.src).2)
          (-((l e.src).2 - e.a.2 + e.b.2 - (l e.dst).2))) := by
  simp only [normConsume, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_sup, Prod.snd_sup]
  omega

/-- The truncated produce is `h + g` over the integers. -/
theorem normProduce_int {n : Nat} (l : Fin n → Nat × Nat) (e : Edge n) :
    ((normProduce l e).1 : Int) =
        (normConsume l e).1 + ((l e.src).1 - e.a.1 + e.b.1 - (l e.dst).1) ∧
      ((normProduce l e).2 : Int) =
        (normConsume l e).2 + ((l e.src).2 - e.a.2 + e.b.2 - (l e.dst).2) := by
  simp only [normProduce, normConsume, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_sup, Prod.snd_sup]
  omega

variable {S}

private theorem step_project {l : Fin S.n → Nat × Nat}
    {c d : Fin S.n × (Nat × Nat)} (h : Step (normalize S l) c d) :
    Step S (c.1, l c.1 + c.2) (d.1, l d.1 + d.2) := by
  obtain ⟨v, x⟩ := c
  obtain ⟨e', mem', src, guard, rfl⟩ := h
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
  change e.src = v at src
  subst src
  change normConsume l e ≤ x at guard
  refine ⟨e, mem, rfl, ?_, ?_⟩
  · simp only [normConsume, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_sup, Prod.snd_sup] at guard ⊢
    omega
  · change (e.dst, l e.dst + (x - normConsume l e + normProduce l e)) = _
    simp only [normProduce, normConsume, Prod.ext_iff, Prod.le_def, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_sup, Prod.snd_sup, true_and]
      at guard ⊢
    omega

/-- Every normalized winning path projects to an original winning path. -/
theorem win_of_win_normalize {l : Fin S.n → Nat × Nat} {v : Fin S.n} {z : Nat × Nat}
    (h : Win (normalize S l) v z) : Win S v (l v + z) := by
  obtain ⟨d, path, s', mem', below⟩ := h
  have lift : ∀ {c f}, Relation.ReflTransGen (Step (normalize S l)) c f →
      Relation.ReflTransGen (Step S) (c.1, l c.1 + c.2) (f.1, l f.1 + f.2) := by
    intro c f p
    induction p with
    | refl => exact .refl
    | tail _ step ih => exact ih.tail (step_project step)
  refine ⟨(d.1, l d.1 + d.2), lift path, ?_⟩
  obtain ⟨s, mem, rfl⟩ := List.mem_map.mp mem'
  refine ⟨s, mem, ?_⟩
  simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at below ⊢
  omega

private theorem win_normalize_of_path {l : Fin S.n → Nat × Nat}
    (hl : ∀ v x, Win S v x → l v ≤ x) {c d : Fin S.n × (Nat × Nat)}
    (path : Relation.ReflTransGen (Step S) c d) (cover : Covers S d.1 d.2) :
    Win (normalize S l) c.1 (c.2 - l c.1) := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨s, mem, below⟩ := cover
    refine win_of_covers _ ⟨s - l d.1, List.mem_map_of_mem mem, ?_⟩
    simp only [Prod.le_def, Prod.fst_sub, Prod.snd_sub] at below ⊢
    omega
  | head step rest ih =>
    rename_i c c'
    have wc : Win S c.1 c.2 := win_of_path S (Relation.ReflTransGen.head step rest) cover
    have wc' : Win S c'.1 c'.2 := win_of_path S rest cover
    have lc := hl _ _ wc
    have lc' := hl _ _ wc'
    obtain ⟨v, x⟩ := c
    obtain ⟨e, mem, src, guard, rfl⟩ := step
    change e.src = v at src
    subst src
    refine win_of_step (normalize S l) (c := (e.src, x - l e.src))
      (d := (e.dst, (x - e.a + e.b) - l e.dst))
      ⟨normEdge l e, List.mem_map_of_mem mem, rfl, ?_, ?_⟩ ih
    · change normConsume l e ≤ x - l e.src
      simp only [normConsume, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, Prod.fst_sup, Prod.snd_sup] at guard lc lc' ⊢
      omega
    · refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      · simp only [normEdge, normProduce, normConsume, Prod.le_def, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_sup, Prod.snd_sup]
          at guard lc lc' ⊢
        omega

/-- Theorem C. Only a lower bound on every winning marking is assumed; no W2. -/
theorem win_normalize_iff {l : Fin S.n → Nat × Nat} (hl : ∀ v x, Win S v x → l v ≤ x)
    (v : Fin S.n) (z : Nat × Nat) : Win (normalize S l) v z ↔ Win S v (l v + z) := by
  refine ⟨win_of_win_normalize, fun ⟨d, path, cover⟩ => ?_⟩
  have h := win_normalize_of_path hl path cover
  have eq : l v + z - l v = z := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  rwa [eq] at h

/-! ## Geometry under W2 -/

variable (S)

/-- Normalized losing coordinates, read in the original source. -/
def NLose (l : Fin S.n → Nat × Nat) (v : Fin S.n) : Set (Nat × Nat) :=
  {z | ¬ Win S v (l v + z)}

/-- `l v` is a lower bound of the winning set and touches both axes when it is nonempty. -/
def IsMinima (l : Fin S.n → Nat × Nat) (v : Fin S.n) : Prop :=
  (∀ x ∈ WinSet S v, l v ≤ x) ∧
    (Coreachable S v →
      (∃ x ∈ WinSet S v, x.1 = (l v).1) ∧ (∃ y ∈ WinSet S v, y.2 = (l v).2))

def Box (P Q : Nat) : Set (Nat × Nat) := {z | z.1 < P ∧ z.2 < Q}

variable {S}

theorem lose_normalize_eq {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    (v : Fin S.n) : Lose (normalize S l) v = NLose S l v := by
  ext z
  exact not_congr (win_normalize_iff (fun v x h => (m v).1 x h) v z)

theorem nlose_eq_univ {l : Fin S.n → Nat × Nat} {v : Fin S.n} (c : ¬ Coreachable S v) :
    NLose S l v = Set.univ :=
  Set.ext fun _ => ⟨fun _ => trivial, fun _ h => c ⟨_, h⟩⟩

theorem lose_normalize_eq_univ {l : Fin S.n → Nat × Nat} {v : Fin S.n}
    (c : ¬ Coreachable S v) : Lose (normalize S l) v = Set.univ :=
  Set.ext fun _ => ⟨fun _ => trivial, fun _ h => c ⟨_, win_of_win_normalize h⟩⟩

theorem maxClosed_univ : MaxClosed Set.univ := fun _ _ _ _ => trivial

theorem maxClosed_box (P Q : Nat) : MaxClosed (Box P Q) := by
  rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩
  simp only [Box, Set.mem_setOf_eq, Prod.fst_sup, Prod.snd_sup]
  omega

theorem maxClosed_of_w2At {l : Fin S.n → Nat × Nat} {v : Fin S.n} (m : IsMinima S l v)
    (c : Coreachable S v) (w : W2At S v) : MaxClosed (NLose S l v) := by
  obtain ⟨⟨x1, wx1, ex1⟩, ⟨x2, wx2, ex2⟩⟩ := m.2 c
  rcases w with empty | ⟨p, hp⟩ | ⟨p, q, hpq⟩
  · obtain ⟨x, hx⟩ := c
    have : x ∈ WinSet S v := hx
    rw [empty] at this
    exact False.elim this
  · have win : ∀ x, Win S v x ↔ p ≤ x := fun x => by
      have := Set.ext_iff.mp hp x
      exact this
    have lp := m.1 p ((win p).2 le_rfl)
    have a1 := (win x1).1 wx1
    have a2 := (win x2).1 wx2
    intro z hz
    exfalso
    apply hz
    apply (win _).2
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at lp a1 a2 ⊢
    omega
  · have win : ∀ x, Win S v x ↔ p ≤ x ∨ q ≤ x := fun x => by
      have := Set.ext_iff.mp hpq x
      exact this
    have lp := m.1 p ((win p).2 (Or.inl le_rfl))
    have lq := m.1 q ((win q).2 (Or.inr le_rfl))
    have a1 := (win x1).1 wx1
    have a2 := (win x2).1 wx2
    intro z hz z' hz'
    change ¬ Win S v _ at hz hz' ⊢
    rw [win] at hz hz' ⊢
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sup, Prod.snd_sup]
      at lp lq a1 a2 hz hz' ⊢
    omega

theorem box_of_maxClosed {l : Fin S.n → Nat × Nat} {v : Fin S.n} (m : IsMinima S l v)
    (c : Coreachable S v) (mc : MaxClosed (NLose S l v)) :
    ∃ P Q, NLose S l v = Box P Q := by
  classical
  obtain ⟨⟨x1, wx1, ex1⟩, ⟨x2, wx2, ex2⟩⟩ := m.2 c
  have lx1 := m.1 x1 wx1
  have lx2 := m.1 x2 wx2
  have down : ∀ z z', z ∈ NLose S l v → z' ≤ z → z' ∈ NLose S l v := by
    intro z z' hz le w
    apply hz
    refine win_mono S w ?_
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at le ⊢
    omega
  have bound1 : ∃ k, (k, 0) ∉ NLose S l v := by
    refine ⟨x2.1 - (l v).1, fun h => h ?_⟩
    refine win_mono S wx2 ?_
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at lx2 ⊢
    omega
  have bound2 : ∃ k, (0, k) ∉ NLose S l v := by
    refine ⟨x1.2 - (l v).2, fun h => h ?_⟩
    refine win_mono S wx1 ?_
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at lx1 ⊢
    omega
  refine ⟨Nat.find bound1, Nat.find bound2, Set.ext fun z => ⟨fun hz => ⟨?_, ?_⟩, ?_⟩⟩
  · by_contra big
    exact Nat.find_spec bound1 (down z _ hz ⟨Nat.le_of_not_lt big, Nat.zero_le _⟩)
  · by_contra big
    exact Nat.find_spec bound2 (down z _ hz ⟨Nat.zero_le _, Nat.le_of_not_lt big⟩)
  · rintro ⟨h1, h2⟩
    have p1 : (z.1, 0) ∈ NLose S l v := not_not.mp (Nat.find_min bound1 h1)
    have p2 : (0, z.2) ∈ NLose S l v := not_not.mp (Nat.find_min bound2 h2)
    have := mc _ p1 _ p2
    have eq : ((z.1, 0) ⊔ (0, z.2) : Nat × Nat) = z := by
      simp only [Prod.ext_iff, Prod.fst_sup, Prod.snd_sup]
      omega
    rwa [eq] at this

theorem w2At_of_box {l : Fin S.n → Nat × Nat} {v : Fin S.n} (m : IsMinima S l v)
    {P Q : Nat} (hb : NLose S l v = Box P Q) : W2At S v := by
  have lose : ∀ z, ¬ Win S v (l v + z) ↔ z.1 < P ∧ z.2 < Q := fun z =>
    Set.ext_iff.mp hb z
  refine Or.inr (Or.inr ⟨l v + (P, 0), l v + (0, Q), Set.ext fun x => ?_⟩)
  change Win S v x ↔ (l v + (P, 0) ≤ x ∨ l v + (0, Q) ≤ x)
  constructor
  · intro w
    have lx := m.1 x w
    have eq : l v + (x - l v) = x := by
      simp only [Prod.ext_iff, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] at lx ⊢
      omega
    have h := (not_congr (lose (x - l v))).mp (by rw [eq]; exact not_not.mpr w)
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      at lx h ⊢
    omega
  · intro mem
    have lx : l v ≤ x ∧ (P ≤ x.1 - (l v).1 ∨ Q ≤ x.2 - (l v).2) := by
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add] at mem ⊢
      omega
    have eq : l v + (x - l v) = x := by
      simp only [Prod.ext_iff, Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] at lx ⊢
      omega
    have h := not_not.mp ((not_congr (lose (x - l v))).mpr (by
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega))
    rwa [eq] at h

/-- Geometry: at a coreachable control, width two is max-closure of the losing set. -/
theorem w2At_iff_maxClosed {l : Fin S.n → Nat × Nat} {v : Fin S.n} (m : IsMinima S l v)
    (c : Coreachable S v) : W2At S v ↔ MaxClosed (NLose S l v) :=
  ⟨maxClosed_of_w2At m c, fun mc =>
    let ⟨_, _, hb⟩ := box_of_maxClosed m c mc
    w2At_of_box m hb⟩

/-- The box form of a max-closed normalized losing set. -/
theorem maxClosed_iff_box {l : Fin S.n → Nat × Nat} {v : Fin S.n} (m : IsMinima S l v)
    (c : Coreachable S v) : MaxClosed (NLose S l v) ↔ ∃ P Q, NLose S l v = Box P Q :=
  ⟨box_of_maxClosed m c, fun ⟨P, Q, hb⟩ => hb ▸ maxClosed_box P Q⟩

/-- Geometry stated on the normalized source itself. -/
theorem w2At_iff_maxClosed_normalize {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {v : Fin S.n} (c : Coreachable S v) :
    W2At S v ↔ MaxClosed (Lose (normalize S l) v) := by
  rw [lose_normalize_eq m]
  exact w2At_iff_maxClosed (m v) c

/-- The box form, stated on the normalized source itself. -/
theorem maxClosed_iff_box_normalize {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {v : Fin S.n} (c : Coreachable S v) :
    MaxClosed (Lose (normalize S l) v) ↔ ∃ P Q, Lose (normalize S l) v = Box P Q := by
  rw [lose_normalize_eq m]
  exact maxClosed_iff_box (m v) c

/-! ## Finite box derivations (Theorem D) -/

variable (S)

/-- Finite box labels: start, enabled transfer at the label maximum, and join. -/
inductive Deriv (r : Fin S.n) (z : Nat × Nat) : Fin S.n → Nat × Nat → Prop
  | init : Deriv r z r z
  | transfer {v : Fin S.n} {u : Nat × Nat} (e : Edge S.n) :
      Deriv r z v u → e ∈ S.edges → e.src = v → e.a ≤ u →
        Deriv r z e.dst (u - e.a + e.b)
  | join {v : Fin S.n} {u u' : Nat × Nat} :
      Deriv r z v u → Deriv r z v u' → Deriv r z v (u ⊔ u')

/-- Some derived label covers an actual seed of its control. -/
def Hit (r : Fin S.n) (z : Nat × Nat) : Prop :=
  ∃ v u, Deriv S r z v u ∧ ∃ s ∈ S.seeds v, s ≤ u

variable {S}

theorem reach_of_deriv {r : Fin S.n} {z : Nat × Nat} {v : Fin S.n} {u : Nat × Nat}
    (d : Deriv S r z v u) : Reach S r v := by
  induction d with
  | init => exact .refl
  | transfer e _ mem src _ ih => exact ih.tail ⟨e, mem, src, rfl⟩
  | join _ _ ih _ => exact ih

/-- Completeness: a winning path is a transfer-only derivation. -/
theorem hit_of_win {r : Fin S.n} {z : Nat × Nat} (h : Win S r z) : Hit S r z := by
  obtain ⟨d, path, cover⟩ := h
  have lift : ∀ {f}, Relation.ReflTransGen (Step S) (r, z) f → Deriv S r z f.1 f.2 := by
    intro f p
    induction p with
    | refl => exact .init
    | tail _ step ih =>
      obtain ⟨e, mem, src, guard, rfl⟩ := step
      exact .transfer e ih mem src guard
  exact ⟨d.1, d.2, lift path, cover⟩

/-- Soundness under max-closed losing sets on the graph-forward cone of `r`. -/
theorem win_of_hit {r : Fin S.n} {z : Nat × Nat}
    (inv : ∀ v, Reach S r v → MaxClosed (Lose S v)) (h : Hit S r z) : Win S r z := by
  by_contra lose
  have key : ∀ {v u}, Deriv S r z v u → ¬ Win S v u := by
    intro v u d
    induction d with
    | init => exact lose
    | transfer e _ mem src guard ih =>
      exact fun w => ih (win_of_step S (c := (_, _)) ⟨e, mem, src, guard, rfl⟩ w)
    | join d _ ih ih' => exact inv _ (reach_of_deriv d) _ ih _ ih'
  obtain ⟨v, u, d, cover⟩ := h
  exact key d (win_of_covers S cover)

theorem reach_of_reach_normalize {l : Fin S.n → Nat × Nat} {r v : Fin S.n}
    (h : Reach (normalize S l) r v) : Reach S r v := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨e', mem', src, dst⟩ := edge
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
    exact ih.tail ⟨e, mem, src, dst⟩

/-- Theorem D, forward-cone form: width two on the graph-forward cone of `r` suffices. -/
theorem win_normalize_iff_hit {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) (z : Nat × Nat) :
    Win (normalize S l) r z ↔ Hit (normalize S l) r z := by
  refine ⟨hit_of_win, win_of_hit fun v reach => ?_⟩
  by_cases c : Coreachable S v
  · exact (w2At_iff_maxClosed_normalize m c).1 (cone v (reach_of_reach_normalize reach))
  · rw [lose_normalize_eq_univ c]
    exact maxClosed_univ

/-- Theorem D in original coordinates. -/
theorem win_iff_hit {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    {r : Fin S.n} (cone : ∀ v, Reach S r v → W2At S v) (z : Nat × Nat) :
    Win S r (l r + z) ↔ Hit (normalize S l) r z := by
  rw [← win_normalize_iff (fun v x h => (m v).1 x h)]
  exact win_normalize_iff_hit m cone z

/-- Theorem D under the all-control promise. -/
theorem win_iff_hit_of_w2 {l : Fin S.n → Nat × Nat} (m : ∀ v, IsMinima S l v)
    (w2 : ∀ v, W2At S v) (r : Fin S.n) (z : Nat × Nat) :
    Win S r (l r + z) ↔ Hit (normalize S l) r z :=
  win_iff_hit m (fun v _ => w2 v) z

end Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Edge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Edge

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Source

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Step

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Covers

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Win' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.WinSet' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.WinSet

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Lose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Lose

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Coreachable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Coreachable

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.W2At' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.W2At

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.EdgeRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.EdgeRel

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Reach

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.MaxClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.MaxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.step_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.step_lift

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.path_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.path_lift

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.isUpperSet_winSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.isUpperSet_winSet

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_covers

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_step

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_path

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_nil

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normConsume' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normConsume

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normProduce' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normProduce

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normEdge

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normalize' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normConsume_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normConsume_int

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normProduce_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.normProduce_int

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_win_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_win_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_normalize_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_normalize_iff

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.NLose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.NLose

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.IsMinima' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.IsMinima

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Box' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Box

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.lose_normalize_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.lose_normalize_eq

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.nlose_eq_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.nlose_eq_univ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.lose_normalize_eq_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.lose_normalize_eq_univ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_univ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_univ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_box

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_of_w2At' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_of_w2At

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.box_of_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.box_of_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_of_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_of_box

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_iff_maxClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_iff_maxClosed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_iff_box' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_iff_box

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_iff_maxClosed_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.w2At_iff_maxClosed_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_iff_box_normalize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.maxClosed_iff_box_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Deriv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Deriv

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Hit' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.Hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.reach_of_deriv' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.reach_of_deriv

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.hit_of_win' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.hit_of_win

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_of_hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.reach_of_reach_normalize' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.reach_of_reach_normalize

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_normalize_iff_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_normalize_iff_hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_iff_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_iff_hit

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_iff_hit_of_w2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis.win_iff_hit_of_w2
