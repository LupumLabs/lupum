import Minerva.Experiments.FutureEvidence.TwoCounterBackwardBasis
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Max-plus closure on an activated two-counter graph

A box label is bottom or a vector over `Nat ∪ {∞}`. On a fixed edge list `A`, every
edge moves a label by `c - a + b` with no guard test. The coordinates are solved
together by `n` synchronous rounds: bottom is the shared unreached flag and each
coordinate is a scalar max-plus relaxation. A coordinate that improves in round `n`
lies on the forward closure of a positive cycle; the result tags that coordinate
with `∞` at every control that the improved controls reach. The only infinity
arithmetic is `∞ - a + b = ∞`. One call stores rounds `n - 1` and `n`, the improvement
flags and the tag marks as lists (`table`), so each is evaluated once and a control
reads its label by lookup (`maxPlus_apply`).

Proved facts: the result lies above the start and is closed under every edge of `A`
with no guard premise (`move_le_maxPlus`). If every edge of `A` is enabled at the
start, every label of the result is dominated by a family that contains the start
and is closed under guarded transfer and join (`den_maxPlus_subset`). The tag
argument uses the pigeonhole principle on an improvement chain of `n + 1` controls
and pumps the positive cycle that it exposes. The number of rounds is `n`; no
magnitude bounds a loop.
-/

namespace Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus

open TwoCounterBackwardBasis

/-! ## Coordinates with infinity -/

/-- A coordinate in `Nat ∪ {∞}`. -/
inductive Ext
  | fin (k : Nat)
  | top
  deriving DecidableEq

/-- Coordinate order, as a Boolean test. -/
def eleb : Ext → Ext → Bool
  | .fin a, .fin b => decide (a ≤ b)
  | .fin _, .top => true
  | .top, .fin _ => false
  | .top, .top => true

/-- Coordinate order. -/
def ELe (x y : Ext) : Prop := eleb x y = true

/-- Coordinate maximum. -/
def emax : Ext → Ext → Ext
  | .fin a, .fin b => .fin (max a b)
  | _, _ => .top

/-- Truncated `c - a + b`. Infinity stays infinity. -/
def eshift (a b : Nat) : Ext → Ext
  | .fin k => .fin (k - a + b)
  | .top => .top

theorem ele_fin {a b : Nat} : ELe (.fin a) (.fin b) ↔ a ≤ b := by
  simp [ELe, eleb]

theorem ele_top (x : Ext) : ELe x .top := by
  cases x <;> rfl

private theorem not_top_le_fin {k : Nat} : ¬ ELe .top (.fin k) := by
  simp [ELe, eleb]

private theorem ele_refl (x : Ext) : ELe x x := by
  cases x <;> simp [ELe, eleb]

theorem ele_trans {x y w : Ext} (h : ELe x y) (h' : ELe y w) : ELe x w := by
  cases x <;> cases y <;> cases w <;> simp_all [ELe, eleb]
  omega

private theorem ele_antisymm {x y : Ext} (h : ELe x y) (h' : ELe y x) : x = y := by
  cases x <;> cases y <;> simp_all [ELe, eleb]
  omega

private theorem fin_zero_le (x : Ext) : ELe (.fin 0) x := by
  cases x <;> simp [ELe, eleb]

private theorem emax_eq (x y : Ext) : emax x y = x ∨ emax x y = y := by
  cases x <;> cases y <;> simp [emax]
  omega

private theorem ele_emax_left (x y : Ext) : ELe x (emax x y) := by
  cases x <;> cases y <;> simp [emax, ELe, eleb]

private theorem ele_emax_right (x y : Ext) : ELe y (emax x y) := by
  cases x <;> cases y <;> simp [emax, ELe, eleb]

private theorem emax_ele {x y w : Ext} (h : ELe x w) (h' : ELe y w) : ELe (emax x y) w := by
  cases x <;> cases y <;> cases w <;> simp_all [emax, ELe, eleb]

private theorem fin_le_emax {t : Nat} {x y : Ext} (h : ELe (.fin t) (emax x y)) :
    ELe (.fin t) x ∨ ELe (.fin t) y := by
  rcases emax_eq x y with eq | eq <;> rw [eq] at h
  · exact Or.inl h
  · exact Or.inr h

private theorem eshift_mono {a b : Nat} {x y : Ext} (h : ELe x y) :
    ELe (eshift a b x) (eshift a b y) := by
  cases x <;> cases y <;> simp_all [eshift, ELe, eleb]
  omega

private theorem fin_le_eshift {a b s : Nat} {c : Ext} (h : ELe (.fin s) c) :
    ELe (.fin (s - a + b)) (eshift a b c) :=
  eshift_mono h

/-! ## Labels -/

/-- Bottom, or an upper vector with coordinates in `Nat ∪ {∞}`. -/
abbrev Label := Option (Ext × Ext)

/-- Select coordinate `false` (first) or `true` (second). -/
def pick {α : Type} (j : Bool) (p : α × α) : α := bif j then p.2 else p.1

/-- Label order; bottom is least. -/
def XLe : Label → Label → Prop
  | none, _ => True
  | some _, none => False
  | some u, some w => ELe u.1 w.1 ∧ ELe u.2 w.2

/-- Label join: coordinatewise maximum. -/
def xjoin : Label → Label → Label
  | none, y => y
  | some u, none => some u
  | some u, some w => some (emax u.1 w.1, emax u.2 w.2)

/-- Unguarded transfer along an edge. -/
def xmove {n : Nat} (e : Edge n) : Label → Label
  | none => none
  | some U => some (eshift e.a.1 e.b.1 U.1, eshift e.a.2 e.b.2 U.2)

/-- The whole consume vector is below the label. -/
def Enabled {n : Nat} (e : Edge n) (L : Label) : Prop :=
  ∃ U, L = some U ∧ ELe (.fin e.a.1) U.1 ∧ ELe (.fin e.a.2) U.2

/-- Downward denotation of one label. -/
def LDen (L : Label) : Set (Nat × Nat) :=
  {x | ∃ U, L = some U ∧ ELe (.fin x.1) U.1 ∧ ELe (.fin x.2) U.2}

/-- Downward denotation of a label family. -/
def Den {n : Nat} (F : Fin n → Label) (v : Fin n) : Set (Nat × Nat) := LDen (F v)

/-- Markings below some member of a set family. -/
def Low {n : Nat} (D : Fin n → Set (Nat × Nat)) (v : Fin n) : Set (Nat × Nat) :=
  {x | ∃ u ∈ D v, x ≤ u}

theorem xle_refl (L : Label) : XLe L L := by
  rcases L with _ | ⟨u1, u2⟩
  · trivial
  · exact ⟨ele_refl _, ele_refl _⟩

theorem xle_trans {x y w : Label} (h : XLe x y) (h' : XLe y w) : XLe x w := by
  rcases x with _ | ⟨x1, x2⟩
  · trivial
  rcases y with _ | ⟨y1, y2⟩
  · exact absurd h id
  rcases w with _ | ⟨w1, w2⟩
  · exact absurd h' id
  exact ⟨ele_trans h.1 h'.1, ele_trans h.2 h'.2⟩

theorem enabled_mono {n : Nat} {e : Edge n} {L L' : Label} (h : Enabled e L) (le : XLe L L') :
    Enabled e L' := by
  obtain ⟨U, rfl, h1, h2⟩ := h
  rcases L' with _ | U'
  · exact absurd le id
  exact ⟨U', rfl, ele_trans h1 le.1, ele_trans h2 le.2⟩

theorem lden_mono {L L' : Label} (le : XLe L L') : LDen L ⊆ LDen L' := by
  rintro x ⟨U, rfl, h1, h2⟩
  rcases L' with _ | U'
  · exact absurd le id
  exact ⟨U', rfl, ele_trans h1 le.1, ele_trans h2 le.2⟩

/-- An enabled concrete transfer stays below the unguarded label transfer. -/
theorem move_mem_lden {n : Nat} {e : Edge n} {L : Label} {u : Nat × Nat} (h : u ∈ LDen L) :
    u - e.a + e.b ∈ LDen (xmove e L) := by
  obtain ⟨U, rfl, h1, h2⟩ := h
  exact ⟨_, rfl, fin_le_eshift h1, fin_le_eshift h2⟩

theorem lden_sup {L : Label} {x y : Nat × Nat} (hx : x ∈ LDen L) (hy : y ∈ LDen L) :
    x ⊔ y ∈ LDen L := by
  obtain ⟨U, rfl, x1, x2⟩ := hx
  obtain ⟨U', eq, y1, y2⟩ := hy
  cases eq
  refine ⟨U, rfl, ?_, ?_⟩ <;> simp only [Prod.fst_sup, Prod.snd_sup]
  · rcases Nat.le_total x.1 y.1 with le | le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]
  · rcases Nat.le_total x.2 y.2 with le | le
    · rwa [max_eq_right le]
    · rwa [max_eq_left le]

theorem lden_down {L : Label} {x y : Nat × Nat} (hy : y ∈ LDen L) (le : x ≤ y) :
    x ∈ LDen L := by
  obtain ⟨U, rfl, y1, y2⟩ := hy
  exact ⟨U, rfl, ele_trans (ele_fin.2 le.1) y1, ele_trans (ele_fin.2 le.2) y2⟩

private theorem xle_join_left (x y : Label) : XLe x (xjoin x y) := by
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · trivial
  · trivial
  · exact xle_refl _
  · exact ⟨ele_emax_left _ _, ele_emax_left _ _⟩

private theorem xle_join_right (x y : Label) : XLe y (xjoin x y) := by
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · trivial
  · exact xle_refl _
  · trivial
  · exact ⟨ele_emax_right _ _, ele_emax_right _ _⟩

private theorem join_xle {x y w : Label} (h : XLe x w) (h' : XLe y w) : XLe (xjoin x y) w := by
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · trivial
  · exact h'
  · exact h
  · rcases w with _ | ⟨w1, w2⟩
    · exact absurd h id
    · exact ⟨emax_ele h.1 h'.1, emax_ele h.2 h'.2⟩

private theorem xle_foldr_init (l : List Label) (b : Label) : XLe b (l.foldr xjoin b) := by
  induction l with
  | nil => exact xle_refl b
  | cons x l ih => exact xle_trans ih (xle_join_right _ _)

private theorem xle_foldr_mem {l : List Label} {x : Label} (mem : x ∈ l) (b : Label) :
    XLe x (l.foldr xjoin b) := by
  induction l with
  | nil => cases mem
  | cons y l ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact xle_join_left _ _
    · exact xle_trans (ih mem) (xle_join_right _ _)

/-! ## Scalar views -/

/-- One coordinate of a label; bottom stays bottom. -/
def coord (j : Bool) (L : Label) : Option Ext := L.map (pick j)

/-- Scalar order with bottom. -/
def OLe : Option Ext → Option Ext → Prop
  | none, _ => True
  | some _, none => False
  | some x, some y => ELe x y

private theorem ole_trans {x y w : Option Ext} (h : OLe x y) (h' : OLe y w) : OLe x w := by
  rcases x with _ | x
  · trivial
  rcases y with _ | y
  · exact absurd h id
  rcases w with _ | w
  · exact absurd h' id
  exact ele_trans h h'

private theorem ole_antisymm {x y : Option Ext} (h : OLe x y) (h' : OLe y x) : x = y := by
  rcases x with _ | x <;> rcases y with _ | y
  · rfl
  · exact absurd h' id
  · exact absurd h id
  · exact congrArg some (ele_antisymm h h')

private theorem ole_coord {x y : Label} (h : XLe x y) (j : Bool) : OLe (coord j x) (coord j y) := by
  rcases x with _ | ⟨x1, x2⟩
  · trivial
  rcases y with _ | ⟨y1, y2⟩
  · exact absurd h id
  cases j
  · exact h.1
  · exact h.2

private theorem coord_xmove {n : Nat} (e : Edge n) (j : Bool) (L : Label) :
    coord j (xmove e L) = (coord j L).map (eshift (pick j e.a) (pick j e.b)) := by
  rcases L with _ | ⟨u1, u2⟩ <;> cases j <;> rfl

private theorem coord_xjoin (j : Bool) (x y : Label) :
    coord j (xjoin x y) = coord j x ∨ coord j (xjoin x y) = coord j y := by
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · cases j
    · rcases emax_eq x1 y1 with eq | eq
      · exact Or.inl (by simp [coord, xjoin, pick, eq])
      · exact Or.inr (by simp [coord, xjoin, pick, eq])
    · rcases emax_eq x2 y2 with eq | eq
      · exact Or.inl (by simp [coord, xjoin, pick, eq])
      · exact Or.inr (by simp [coord, xjoin, pick, eq])

private theorem coord_foldr (j : Bool) (l : List Label) (b : Label) :
    coord j (l.foldr xjoin b) = coord j b ∨
      ∃ x ∈ l, coord j (l.foldr xjoin b) = coord j x := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y l ih =>
    rcases coord_xjoin j y (l.foldr xjoin b) with eq | eq
    · exact Or.inr ⟨y, List.mem_cons_self, eq⟩
    · rw [List.foldr_cons, eq]
      rcases ih with ih | ⟨x, mem, ih⟩
      · exact Or.inl ih
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ mem, ih⟩

/-- A scalar lower bound: the coordinate is present and at least `t`. -/
def Above (o : Option Ext) (t : Nat) : Prop := ∃ c, o = some c ∧ ELe (.fin t) c

private theorem above_mono {o o' : Option Ext} {t s : Nat} (h : Above o t) (le : OLe o o')
    (st : s ≤ t) : Above o' s := by
  obtain ⟨c, rfl, h⟩ := h
  rcases o' with _ | c'
  · exact absurd le id
  exact ⟨c', rfl, ele_trans (ele_trans (ele_fin.2 st) h) le⟩

/-! ## Synchronous rounds -/

variable {n : Nat}

/-- Transfers of `A` that arrive at `v`. -/
def arrive (A : List (Edge n)) (F : Fin n → Label) (v : Fin n) : List Label :=
  A.map fun e => if e.dst = v then xmove e (F e.src) else none

/-- One synchronous round over `A`, with no guard test; old values are kept. -/
def relax (A : List (Edge n)) (F : Fin n → Label) : Fin n → Label :=
  fun v => (arrive A F v).foldr xjoin (F v)

/-- Read a stored round; absent entries are bottom. -/
def fetch (l : List Label) (v : Fin n) : Label := l.getD v.val none

/-- Read a stored flag list; absent entries are false. -/
def fetchB (l : List Bool) (v : Fin n) : Bool := l.getD v.val false

theorem fetch_ofFn (F : Fin n → Label) : fetch (List.ofFn F) = F :=
  funext fun v => by simp [fetch]

theorem fetchB_ofFn (T : Fin n → Bool) : fetchB (List.ofFn T) = T :=
  funext fun v => by simp [fetchB]

/-- Rounds are stored as label lists, so each round is evaluated once. -/
def layers (A : List (Edge n)) (B : Fin n → Label) : Nat → List Label
  | 0 => List.ofFn B
  | k + 1 => List.ofFn (relax A (fetch (layers A B k)))

def layer (A : List (Edge n)) (B : Fin n → Label) (k : Nat) : Fin n → Label :=
  fetch (layers A B k)

theorem layer_zero (A : List (Edge n)) (B : Fin n → Label) : layer A B 0 = B :=
  fetch_ofFn _

theorem layer_succ (A : List (Edge n)) (B : Fin n → Label) (k : Nat) :
    layer A B (k + 1) = relax A (layer A B k) :=
  fetch_ofFn _

theorem xle_relax (A : List (Edge n)) (F : Fin n → Label) (v : Fin n) : XLe (F v) (relax A F v) :=
  xle_foldr_init _ _

/-- One round covers the transfer of every edge of `A`. -/
theorem move_le_relax {A : List (Edge n)} {e : Edge n} (mem : e ∈ A) (F : Fin n → Label) :
    XLe (xmove e (F e.src)) (relax A F e.dst) := by
  have := xle_foldr_mem (List.mem_map_of_mem (f := fun e' : Edge n =>
    if e'.dst = e.dst then xmove e' (F e'.src) else none) mem) (F e.dst)
  rw [if_pos rfl] at this
  exact this

theorem layer_mono (A : List (Edge n)) (B : Fin n → Label) {k k' : Nat} (le : k ≤ k')
    (v : Fin n) :
    XLe (layer A B k v) (layer A B k' v) := by
  induction le with
  | refl => exact xle_refl _
  | step _ ih =>
    rw [layer_succ]
    exact xle_trans ih (xle_relax _ _ _)

/-! ## Stabilization of reach flags -/

/-- One edge of `A` from `u` to `v`. -/
def ARel (A : List (Edge n)) (u v : Fin n) : Prop := ∃ e ∈ A, e.src = u ∧ e.dst = v

/-- A chain of predecessors, read backwards from round `K`. -/
private theorem chain (P : Nat → Fin n → Prop) (E : Nat → Fin n → Fin n → Prop)
    (back : ∀ k v, P (k + 1) v → ∃ u, P k u ∧ E k u v) :
    ∀ K v, P K v →
      ∃ g : Nat → Fin n, g K = v ∧ ∀ t < K, P t (g t) ∧ E t (g t) (g (t + 1)) := by
  intro K
  induction K with
  | zero => intro v _; exact ⟨fun _ => v, rfl, fun t lt => absurd lt (Nat.not_lt_zero _)⟩
  | succ K ih =>
    intro v h
    obtain ⟨u, pu, eu⟩ := back K v h
    obtain ⟨g, gK, hg⟩ := ih u pu
    refine ⟨fun t => if t = K + 1 then v else g t, by simp, fun t lt => ?_⟩
    have ne : t ≠ K + 1 := by omega
    simp only [ne, if_false]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · have ne' : t + 1 ≠ K + 1 := by omega
      simp only [ne', if_false]
      exact hg t lt
    · simp only [if_true]
      rw [gK]
      exact ⟨pu, eu⟩

/-- Pigeonhole: `n + 1` rounds over `n` controls repeat a control. -/
private theorem repeat_control (g : Nat → Fin n) : ∃ p q, p < q ∧ q ≤ n ∧ g p = g q := by
  obtain ⟨x, y, ne, eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) => g i) (by simp)
  have nv : x.val ≠ y.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne nv with lt | lt
  · exact ⟨x, y, lt, Nat.lt_succ_iff.mp y.isLt, eq⟩
  · exact ⟨y, x, lt, Nat.lt_succ_iff.mp x.isLt, eq.symm⟩

private theorem flag_mono {A : List (Edge n)} {f : Nat → Fin n → Prop}
    (hf : ∀ k v, f (k + 1) v ↔ f k v ∨ ∃ e ∈ A, e.dst = v ∧ f k e.src) {k k' : Nat}
    (le : k ≤ k') {v : Fin n} (h : f k v) : f k' v := by
  induction le with
  | refl => exact h
  | step _ ih => exact (hf _ v).2 (Or.inl ih)

/-- A reach flag driven by `A` is stable after `n` rounds. -/
private theorem flag_stable {A : List (Edge n)} {f : Nat → Fin n → Prop}
    (hf : ∀ k v, f (k + 1) v ↔ f k v ∨ ∃ e ∈ A, e.dst = v ∧ f k e.src) {v : Fin n}
    (h : f (n + 1) v) : f n v := by
  by_contra fresh
  let P : Nat → Fin n → Prop := fun k v => match k with
    | 0 => True
    | k + 1 => f (k + 1) v ∧ ¬ f k v
  have back : ∀ k v, P (k + 1) v → ∃ u, P k u ∧ f k u := by
    intro k v ⟨now, before⟩
    rcases (hf k v).1 now with old | ⟨e, _, dst, src⟩
    · exact absurd old before
    refine ⟨e.src, ?_, src⟩
    cases k with
    | zero => trivial
    | succ k =>
      refine ⟨src, fun old => before ((hf k v).2 (Or.inr ⟨e, ‹e ∈ A›, dst, old⟩))⟩
  obtain ⟨g, gK, hg⟩ := chain P (fun k u _ => f k u) back (n + 1) v ⟨h, fresh⟩
  obtain ⟨p, q, lt, le, eq⟩ := repeat_control g
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have pq := (hg (q' + 1) (by omega)).1
  have fp := (hg p (by omega)).2
  rw [eq] at fp
  exact pq.2 (flag_mono hf (by omega) fp)

/-- A reach flag holds only on the `A`-forward closure of its start. -/
private theorem flag_origin {A : List (Edge n)} {f : Nat → Fin n → Prop}
    (hf : ∀ k v, f (k + 1) v ↔ f k v ∨ ∃ e ∈ A, e.dst = v ∧ f k e.src) :
    ∀ k v, f k v → ∃ u, f 0 u ∧ Relation.ReflTransGen (ARel A) u v := by
  intro k
  induction k with
  | zero => intro v h; exact ⟨v, h, .refl⟩
  | succ k ih =>
    intro v h
    rcases (hf k v).1 h with old | ⟨e, mem, dst, src⟩
    · exact ih v old
    · obtain ⟨u, fu, path⟩ := ih e.src src
      exact ⟨u, fu, path.tail ⟨e, mem, rfl, dst⟩⟩

private theorem isSome_foldr (l : List Label) (b : Label) :
    (l.foldr xjoin b).isSome = true ↔ b.isSome = true ∨ ∃ x ∈ l, x.isSome = true := by
  induction l with
  | nil => simp
  | cons y l ih =>
    rw [List.foldr_cons]
    have : ∀ x w : Label, (xjoin x w).isSome = true ↔ x.isSome = true ∨ w.isSome = true := by
      intro x w
      rcases x with _ | x <;> rcases w with _ | w <;> simp [xjoin]
    rw [this, ih]
    constructor
    · rintro (h | h | ⟨x, mem, h⟩)
      · exact Or.inr ⟨y, List.mem_cons_self, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ mem, h⟩
    · rintro (h | ⟨x, mem, h⟩)
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨x, mem, h⟩)

private theorem reach_step (A : List (Edge n)) (B : Fin n → Label) (k : Nat) (v : Fin n) :
    (layer A B (k + 1) v).isSome = true ↔
      (layer A B k v).isSome = true ∨
        ∃ e ∈ A, e.dst = v ∧ (layer A B k e.src).isSome = true := by
  rw [layer_succ]
  unfold relax arrive
  rw [isSome_foldr]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨x, mem', h⟩
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp mem'
    by_cases dst : e.dst = v
    · simp only [dst, if_true] at h
      refine ⟨e, mem, dst, ?_⟩
      cases eq : layer A B k e.src with
      | none => rw [eq] at h; exact absurd h (by simp [xmove])
      | some _ => rfl
    · simp [dst] at h
  · rintro ⟨e, mem, dst, h⟩
    refine ⟨_, List.mem_map_of_mem mem, ?_⟩
    simp only [dst, if_true]
    cases eq : layer A B k e.src with
    | none => rw [eq] at h; cases h
    | some _ => rfl

/-! ## Improvement and infinity tags -/

/-- Rounds `n - 1` and `n`. Each round is evaluated once. -/
def lastRounds (A : List (Edge n)) (B : Fin n → Label) : List Label × List Label :=
  let prev := layers A B (n - 1)
  (prev, if n = 0 then prev else List.ofFn (relax A (fetch prev)))

/-- Coordinate `j` changed between two stored rounds. -/
def changed (j : Bool) (prev last : List Label) (v : Fin n) : Bool :=
  decide (coord j (fetch last v) ≠ coord j (fetch prev v))

/-- Coordinate `j` changed between rounds `n - 1` and `n`. -/
def improved (A : List (Edge n)) (B : Fin n → Label) (j : Bool) : Fin n → Bool :=
  changed j (lastRounds A B).1 (lastRounds A B).2

private theorem fetch_ofFn_apply (F : Fin n → Label) (v : Fin n) :
    fetch (List.ofFn F) v = F v := by
  simp [fetch]

private theorem fetch_lastRounds (A : List (Edge n)) (B : Fin n → Label) (v : Fin n) :
    fetch (lastRounds A B).2 v = layer A B n v := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    change fetch (if m + 1 = 0 then layers A B (m + 1 - 1) else
        List.ofFn (relax A (fetch (layers A B (m + 1 - 1))))) v =
      fetch (List.ofFn (relax A (fetch (layers A B m)))) v
    rw [if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]

theorem improved_apply (A : List (Edge n)) (B : Fin n → Label) (j : Bool) (v : Fin n) :
    improved A B j v = decide (coord j (layer A B n v) ≠ coord j (layer A B (n - 1) v)) := by
  change decide (coord j (fetch (lastRounds A B).2 v) ≠ _) = _
  rw [fetch_lastRounds]
  rfl

/-- One round of forward flag propagation over `A`. -/
def spread (A : List (Edge n)) (T : Fin n → Bool) : Fin n → Bool :=
  fun v => T v || A.any fun e => decide (e.dst = v) && T e.src

/-- Flag rounds, stored as lists. -/
def marks (A : List (Edge n)) (T : Fin n → Bool) : Nat → List Bool
  | 0 => List.ofFn T
  | k + 1 => List.ofFn (spread A (fetchB (marks A T k)))

/-- Controls that the improved controls of coordinate `j` reach over `A`. -/
def tagged (A : List (Edge n)) (B : Fin n → Label) (j : Bool) : Fin n → Bool :=
  fetchB (marks A (improved A B j) n)

/-- `n` rounds, then `∞` in every tagged coordinate, stored as a label list. The rounds,
the improvement flags and the tag marks are each evaluated once per call; a control
reads its label by lookup. -/
def table (A : List (Edge n)) (B : Fin n → Label) : List Label :=
  let r := lastRounds A B
  let t₁ := marks A (changed false r.1 r.2) n
  let t₂ := marks A (changed true r.1 r.2) n
  List.ofFn fun v : Fin n => match fetch r.2 v with
    | none => none
    | some U => some (bif fetchB t₁ v then .top else U.1, bif fetchB t₂ v then .top else U.2)

/-- The closure, read from the stored table. -/
def maxPlus (A : List (Edge n)) (B : Fin n → Label) : Fin n → Label := fetch (table A B)

theorem fetch_table (A : List (Edge n)) (B : Fin n → Label) : fetch (table A B) = maxPlus A B :=
  rfl

/-- A control reads the label of the per-control form. -/
theorem maxPlus_apply (A : List (Edge n)) (B : Fin n → Label) (v : Fin n) :
    maxPlus A B v =
      match layer A B n v with
      | none => none
      | some U =>
        some (bif tagged A B false v then .top else U.1, bif tagged A B true v then .top else U.2)
    := by
  change fetch (List.ofFn _) v = _
  rw [fetch_ofFn_apply, fetch_lastRounds]
  rfl

private theorem mark_step (A : List (Edge n)) (T : Fin n → Bool) (k : Nat) (v : Fin n) :
    fetchB (marks A T (k + 1)) v = true ↔
      fetchB (marks A T k) v = true ∨
        ∃ e ∈ A, e.dst = v ∧ fetchB (marks A T k) e.src = true := by
  simp only [marks, fetchB_ofFn, spread, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

private theorem tagged_closed {A : List (Edge n)} {B : Fin n → Label} {j : Bool} {e : Edge n}
    (mem : e ∈ A) (h : tagged A B j e.src = true) : tagged A B j e.dst = true :=
  flag_stable (f := fun k v => fetchB (marks A (improved A B j) k) v = true) (mark_step A _)
    ((mark_step A _ n e.dst).2 (Or.inr ⟨e, mem, rfl, h⟩))

private theorem tagged_of_improved {A : List (Edge n)} {B : Fin n → Label} {j : Bool} {v : Fin n}
    (h : improved A B j v = true) : tagged A B j v = true := by
  have : fetchB (marks A (improved A B j) 0) v = true := by
    simp only [marks, fetchB_ofFn]; exact h
  exact flag_mono (f := fun k v => fetchB (marks A (improved A B j) k) v = true) (mark_step A _)
    (Nat.zero_le n) this

theorem layer_le_maxPlus (A : List (Edge n)) (B : Fin n → Label) (v : Fin n) :
    XLe (layer A B n v) (maxPlus A B v) := by
  rw [maxPlus_apply]
  rcases layer A B n v with _ | ⟨u1, u2⟩
  · trivial
  · refine ⟨?_, ?_⟩
    · cases tagged A B false v
      · exact ele_refl _
      · exact ele_top _
    · cases tagged A B true v
      · exact ele_refl _
      · exact ele_top _

theorem base_le_maxPlus (A : List (Edge n)) (B : Fin n → Label) (v : Fin n) :
    XLe (B v) (maxPlus A B v) := by
  have := layer_mono A B (Nat.zero_le n) v
  rw [layer_zero] at this
  exact xle_trans this (layer_le_maxPlus A B v)

private theorem pick_tag (j : Bool) (t1 t2 : Bool) (U : Ext × Ext) :
    pick j ((bif t1 then Ext.top else U.1), (bif t2 then Ext.top else U.2)) =
      bif (bif j then t2 else t1) then .top else pick j U := by
  cases j <;> rfl

private theorem xle_some_iff {u w : Ext × Ext} :
    XLe (some u) (some w) ↔ ∀ j, ELe (pick j u) (pick j w) :=
  ⟨fun h j => by cases j; exacts [h.1, h.2], fun h => ⟨h false, h true⟩⟩

/-- The result is closed under every edge of `A`. No guard premise is needed. -/
theorem move_le_maxPlus {A : List (Edge n)} (B : Fin n → Label) {e : Edge n} (mem : e ∈ A) :
    XLe (xmove e (maxPlus A B e.src)) (maxPlus A B e.dst) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := e.src.isLt; omega⟩
  cases hs : layer A B (m + 1) e.src with
  | none => simp [maxPlus_apply, hs, xmove, XLe]
  | some U =>
    have reach : (layer A B (m + 1) e.dst).isSome = true := by
      refine flag_stable (f := fun k v => (layer A B k v).isSome = true) (reach_step A B)
        ((reach_step A B _ e.dst).2 (Or.inr ⟨e, mem, rfl, ?_⟩))
      rw [hs]; rfl
    obtain ⟨W, hd⟩ := Option.isSome_iff_exists.mp reach
    simp only [maxPlus_apply, hs, hd, xmove]
    have key : ∀ j, ELe (eshift (pick j e.a) (pick j e.b)
        (bif tagged A B j e.src then .top else pick j U))
        (bif tagged A B j e.dst then .top else pick j W) := by
      intro j
      cases td : tagged A B j e.dst
      · cases ts : tagged A B j e.src
        · have quiet : improved A B j e.src = false := by
            cases h : improved A B j e.src
            · rfl
            · rw [tagged_of_improved h] at ts; cases ts
          simp only [improved_apply, decide_eq_false_iff_not, not_not, Nat.add_sub_cancel] at quiet
          have contrib := move_le_relax mem (layer A B m)
          rw [← layer_succ, hd] at contrib
          cases hp : layer A B m e.src with
          | none => rw [hp] at quiet; rw [hs] at quiet; cases quiet
          | some P =>
            rw [hs, hp] at quiet
            simp only [coord, Option.map_some, Option.some.injEq] at quiet
            rw [hp] at contrib
            have := xle_some_iff.mp contrib j
            have eq : pick j ((eshift e.a.1 e.b.1 P.1, eshift e.a.2 e.b.2 P.2) : Ext × Ext) =
                eshift (pick j e.a) (pick j e.b) (pick j P) := by cases j <;> rfl
            rw [eq, ← quiet] at this
            exact this
        · rw [tagged_closed mem ts] at td; cases td
      · exact ele_top _
    exact ⟨by simpa [pick] using key false, by simpa [pick] using key true⟩

/-! ## Domination -/

section Dom

variable {A : List (Edge n)} {B : Fin n → Label} {D : Fin n → Set (Nat × Nat)}

private theorem low_of_coords {v : Fin n} (hjoin : ∀ u ∈ D v, ∀ u' ∈ D v, u ⊔ u' ∈ D v)
    {x : Nat × Nat} (h1 : ∃ u ∈ D v, x.1 ≤ u.1) (h2 : ∃ u ∈ D v, x.2 ≤ u.2) :
    x ∈ Low D v := by
  obtain ⟨u, hu, le⟩ := h1
  obtain ⟨u', hu', le'⟩ := h2
  refine ⟨u ⊔ u', hjoin u hu u' hu', ?_⟩
  simp only [Prod.le_def, Prod.fst_sup, Prod.snd_sup]
  omega

private theorem coord_low {v : Fin n} {L : Label} (hL : LDen L ⊆ Low D v) {U : Ext × Ext}
    (eq : L = some U) {j : Bool} {t : Nat} (h : ELe (.fin t) (pick j U)) :
    ∃ u ∈ D v, t ≤ pick j u := by
  cases j
  · obtain ⟨u, hu, le⟩ := @hL (t, 0) ⟨U, eq, h, fin_zero_le _⟩
    exact ⟨u, hu, le.1⟩
  · obtain ⟨u, hu, le⟩ := @hL (0, t) ⟨U, eq, fin_zero_le _, h⟩
    exact ⟨u, hu, le.2⟩

private theorem low_xjoin {v : Fin n} (hjoin : ∀ u ∈ D v, ∀ u' ∈ D v, u ⊔ u' ∈ D v)
    {x y : Label} (hx : LDen x ⊆ Low D v) (hy : LDen y ⊆ Low D v) :
    LDen (xjoin x y) ⊆ Low D v := by
  rcases x with _ | ⟨x1, x2⟩ <;> rcases y with _ | ⟨y1, y2⟩
  · exact hy
  · exact hy
  · exact hx
  · rintro w ⟨U, eq, h1, h2⟩
    cases eq
    refine low_of_coords hjoin ?_ ?_
    · rcases fin_le_emax h1 with h | h
      · exact coord_low (j := false) hx rfl h
      · exact coord_low (j := false) hy rfl h
    · rcases fin_le_emax h2 with h | h
      · exact coord_low (j := true) hx rfl h
      · exact coord_low (j := true) hy rfl h

private theorem low_foldr {v : Fin n} (hjoin : ∀ u ∈ D v, ∀ u' ∈ D v, u ⊔ u' ∈ D v)
    {l : List Label} {b : Label} (hb : LDen b ⊆ Low D v) (hl : ∀ x ∈ l, LDen x ⊆ Low D v) :
    LDen (l.foldr xjoin b) ⊆ Low D v := by
  induction l with
  | nil => exact hb
  | cons y l ih =>
    exact low_xjoin hjoin (hl y List.mem_cons_self)
      (ih fun x mem => hl x (List.mem_cons_of_mem _ mem))

/-- A finite representative of a coordinate: the value itself, or `t + a` at infinity. -/
private def lift (a t : Nat) : Ext → Nat
  | .fin y => y
  | .top => t + a

private theorem lift_le (a t : Nat) (c : Ext) : ELe (.fin (lift a t c)) c := by
  cases c <;> simp [lift, ELe, eleb]

private theorem le_lift {a t : Nat} {c : Ext} (h : ELe (.fin a) c) : a ≤ lift a t c := by
  cases c <;> simp_all [lift, ELe, eleb]

private theorem lift_move {a b t : Nat} {c : Ext} (h : ELe (.fin t) (eshift a b c)) :
    t ≤ lift a t c - a + b := by
  cases c <;> simp_all [lift, eshift, ELe, eleb]

private theorem low_xmove
    (hmove : ∀ e ∈ A, ∀ u ∈ D e.src, e.a ≤ u → u - e.a + e.b ∈ D e.dst)
    {e : Edge n} (mem : e ∈ A) {L : Label} (en : Enabled e L) (hL : LDen L ⊆ Low D e.src) :
    LDen (xmove e L) ⊆ Low D e.dst := by
  obtain ⟨U, rfl, g1, g2⟩ := en
  rintro x ⟨W, eq, h1, h2⟩
  cases eq
  obtain ⟨u, hu, le⟩ := @hL (lift e.a.1 x.1 U.1, lift e.a.2 x.2 U.2)
    ⟨U, rfl, lift_le _ _ _, lift_le _ _ _⟩
  have a1 := le_lift (t := x.1) g1
  have a2 := le_lift (t := x.2) g2
  have m1 := lift_move h1
  have m2 := lift_move h2
  simp only [Prod.le_def] at le
  refine ⟨u - e.a + e.b, hmove e mem u hu ?_, ?_⟩ <;>
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> omega

theorem enabled_layer (hA : ∀ e ∈ A, Enabled e (B e.src)) {e : Edge n} (mem : e ∈ A)
    (k : Nat) :
    Enabled e (layer A B k e.src) := by
  have := layer_mono A B (Nat.zero_le k) e.src
  rw [layer_zero] at this
  exact enabled_mono (hA e mem) this

/-- Every round is dominated when the start is and every edge of `A` is enabled there. -/
theorem den_layer_subset (hA : ∀ e ∈ A, Enabled e (B e.src))
    (hjoin : ∀ v, ∀ u ∈ D v, ∀ u' ∈ D v, u ⊔ u' ∈ D v)
    (hmove : ∀ e ∈ A, ∀ u ∈ D e.src, e.a ≤ u → u - e.a + e.b ∈ D e.dst)
    (hB : ∀ v, Den B v ⊆ Low D v) : ∀ k v, Den (layer A B k) v ⊆ Low D v := by
  intro k
  induction k with
  | zero => rw [layer_zero]; exact hB
  | succ k ih =>
    intro v
    rw [layer_succ]
    refine low_foldr (hjoin v) (ih v) fun x mem => ?_
    obtain ⟨e, mem', rfl⟩ := List.mem_map.mp mem
    by_cases dst : e.dst = v
    · subst dst
      simp only [if_true]
      exact low_xmove hmove mem' (enabled_layer hA mem' k) (ih e.src)
    · simp only [dst, if_false]
      rintro _ ⟨_, eq, _⟩
      cases eq

/-! ### Positive cycles -/

/-- Coordinate `j` at `v` exceeds every bound in some round. -/
private def Unb (A : List (Edge n)) (B : Fin n → Label) (j : Bool) (v : Fin n) : Prop :=
  ∀ t, ∃ k, Above (coord j (layer A B k v)) t

private theorem above_step {e : Edge n} (mem : e ∈ A) {j : Bool} {k t : Nat}
    (h : Above (coord j (layer A B k e.src)) t) :
    Above (coord j (layer A B (k + 1) e.dst)) (t - pick j e.a + pick j e.b) := by
  have contrib := ole_coord (move_le_relax mem (layer A B k)) j
  rw [← layer_succ, coord_xmove] at contrib
  obtain ⟨c, eq, h⟩ := h
  rw [eq] at contrib
  exact above_mono ⟨_, rfl, fin_le_eshift h⟩ contrib le_rfl

private theorem unb_edge {e : Edge n} (mem : e ∈ A) {j : Bool} (h : Unb A B j e.src) :
    Unb A B j e.dst := by
  intro t
  obtain ⟨k, hk⟩ := h (t + pick j e.a)
  exact ⟨k + 1, above_mono (above_step mem hk) (ole_coord (xle_refl _) j) (by omega)⟩

private theorem unb_path {j : Bool} {u w : Fin n} (path : Relation.ReflTransGen (ARel A) u w)
    (h : Unb A B j u) : Unb A B j w := by
  induction path with
  | refl => exact h
  | tail _ edge ih =>
    obtain ⟨e, mem, rfl, rfl⟩ := edge
    exact unb_edge mem ih

private theorem enabled_coord {e : Edge n} {L : Label} (en : Enabled e L) {j : Bool} {c : Ext}
    (h : coord j L = some c) : ELe (.fin (pick j e.a)) c := by
  obtain ⟨U, rfl, g1, g2⟩ := en
  simp only [coord, Option.map_some, Option.some.injEq] at h
  subst h
  cases j
  · exact g1
  · exact g2

private theorem ole_none {o : Option Ext} (h : OLe o none) : o = none := by
  rcases o with _ | _
  · rfl
  · exact absurd h id

/-- A coordinate that improves in round `n` is unbounded: the improvement chain
repeats a control, and the repeated segment is a positive cycle. -/
private theorem unb_of_improved (hA : ∀ e ∈ A, Enabled e (B e.src)) {j : Bool} {v : Fin n}
    (h : improved A B j v = true) : Unb A B j v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := v.isLt; omega⟩
  let L := layer A B
  let P : Nat → Fin (m + 1) → Prop := fun k w => match k with
    | 0 => True
    | k + 1 => coord j (L (k + 1) w) ≠ coord j (L k w)
  let E : Nat → Fin (m + 1) → Fin (m + 1) → Prop := fun k u w =>
    ∃ e ∈ A, e.src = u ∧ e.dst = w ∧ coord j (L (k + 1) w) = coord j (xmove e (L k u))
  have mono : ∀ {k k'} (w : Fin (m + 1)), k ≤ k' → OLe (coord j (L k w)) (coord j (L k' w)) :=
    fun w le => ole_coord (layer_mono A B le w) j
  have back : ∀ k w, P (k + 1) w → ∃ u, P k u ∧ E k u w := by
    intro k w hp
    change coord j (L (k + 1) w) ≠ coord j (L k w) at hp
    have hstep : L (k + 1) w = (arrive A (L k) w).foldr xjoin (L k w) := by
      change layer A B (k + 1) w = _
      rw [layer_succ]; rfl
    rcases coord_foldr j (arrive A (L k) w) (L k w) with same | ⟨x, xmem, eq⟩
    · rw [← hstep] at same; exact absurd same hp
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp xmem
    rw [← hstep] at eq
    by_cases dst : e.dst = w
    · simp only [dst, if_true] at eq
      refine ⟨e.src, ?_, e, mem, rfl, dst, eq⟩
      cases k with
      | zero => trivial
      | succ k =>
        intro same
        apply hp
        refine ole_antisymm ?_ (mono w (Nat.le_succ _))
        rw [eq, coord_xmove, same, ← coord_xmove]
        have contrib := ole_coord (move_le_relax mem (layer A B k)) j
        rw [← layer_succ, dst] at contrib
        exact contrib
    · simp only [dst, if_false] at eq
      have hn : coord j (L (k + 1) w) = none := eq
      have low := mono w (Nat.le_succ k)
      rw [hn] at low
      exact absurd (hn.trans (ole_none low).symm) hp
  have start : P (m + 1) v := by
    simpa [improved_apply, Nat.add_sub_cancel] using h
  obtain ⟨g, gK, hg⟩ := chain P E back (m + 1) v start
  obtain ⟨p, q, lt, le, eq⟩ := repeat_control g
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have Pall : ∀ t, t ≤ m + 1 → P t (g t) := fun t le => by
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (hg t lt).1
    · rw [gK]; exact start
  have hq : coord j (L (q' + 1) (g (q' + 1))) ≠ coord j (L q' (g (q' + 1))) := Pall (q' + 1) le
  have lowq : OLe (coord j (L p (g p))) (coord j (L q' (g (q' + 1)))) := by
    rw [eq]; exact mono _ (by omega)
  have highq := mono (g (q' + 1)) (Nat.le_succ q')
  have edge : ∀ t, t < m + 1 → ∃ e ∈ A, e.src = g t ∧ e.dst = g (t + 1) ∧
      coord j (L (t + 1) (g (t + 1))) = (coord j (L t (g t))).map
        (eshift (pick j e.a) (pick j e.b)) := by
    intro t lt
    obtain ⟨e, mem, src, dst, eq⟩ := (hg t lt).2
    refine ⟨e, mem, src, dst, ?_⟩
    rw [eq, coord_xmove]
  -- The repeated segment starts at a finite value.
  rcases hp : coord j (L p (g p)) with _ | x
  · exfalso
    have none : ∀ s, p + s ≤ q' + 1 → coord j (L (p + s) (g (p + s))) = none := by
      intro s
      induction s with
      | zero => intro _; exact hp
      | succ s ih =>
        intro le'
        obtain ⟨e, _, _, _, eq'⟩ := edge (p + s) (by omega)
        rw [← Nat.add_assoc, eq', ih (by omega)]
        rfl
    have := none (q' + 1 - p) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at this
    rw [this] at highq hq
    exact hq (ole_none highq).symm
  rcases x with x | _
  swap
  · exfalso
    rw [hp] at lowq
    rcases hc : coord j (L q' (g (q' + 1))) with _ | c
    · rw [hc] at lowq; exact lowq
    rw [hc] at lowq highq hq
    have ct : c = .top := by cases c; exact absurd lowq not_top_le_fin; rfl
    subst ct
    rcases hd : coord j (L (q' + 1) (g (q' + 1))) with _ | d
    · rw [hd] at highq; exact highq
    rw [hd] at highq hq
    have dt : d = .top := by cases d; exact absurd highq not_top_le_fin; rfl
    exact hq (congrArg some dt)
  -- Telescoping along the segment.
  have tele : ∀ s, p + s ≤ q' + 1 → ∃ y, coord j (L (p + s) (g (p + s))) = some (.fin y) ∧
      ∀ k d, Above (coord j (L k (g p))) (x + d) →
        Above (coord j (L (k + s) (g (p + s)))) (y + d) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨x, hp, fun k d h => h⟩
    | succ s ih =>
      intro le'
      obtain ⟨y, hy, H⟩ := ih (by omega)
      obtain ⟨e, mem, src, dst, eq'⟩ := edge (p + s) (by omega)
      have guard : pick j e.a ≤ y := by
        have := enabled_coord (enabled_layer hA mem (p + s)) (j := j) (c := .fin y)
        rw [src] at this
        exact ele_fin.1 (this hy)
      refine ⟨y - pick j e.a + pick j e.b, ?_, fun k d h => ?_⟩
      · rw [← Nat.add_assoc, eq', hy]; rfl
      · have := above_step mem (k := k + s) (by rw [src]; exact H k d h)
        rw [dst, Nat.add_assoc] at this
        exact above_mono this (ole_coord (xle_refl _) j) (by omega)
  obtain ⟨y, hy, H⟩ := tele (q' + 1 - p) (by omega)
  have back' : p + (q' + 1 - p) = q' + 1 := by omega
  rw [back'] at hy H
  have grow : x < y := by
    rw [hp] at lowq
    rw [hy] at highq hq
    rcases hc : coord j (L q' (g (q' + 1))) with _ | c
    · rw [hc] at lowq; exact absurd lowq id
    rw [hc] at lowq highq hq
    cases c with
    | top => exact absurd highq not_top_le_fin
    | fin w =>
      have := ele_fin.1 lowq
      have := ele_fin.1 highq
      have : w ≠ y := fun e => hq (by rw [e])
      omega
  have pump : ∀ t, Above (coord j (L (p + t * (q' + 1 - p)) (g p))) (x + t) := by
    intro t
    induction t with
    | zero => exact ⟨.fin x, by simpa using hp, ele_refl _⟩
    | succ t ih =>
      have := H _ t ih
      rw [← eq, show p + t * (q' + 1 - p) + (q' + 1 - p) = p + (t + 1) * (q' + 1 - p) by
        rw [Nat.succ_mul]; omega] at this
      exact above_mono this (ole_coord (xle_refl _) j) (by omega)
  have unbc : Unb A B j (g p) := fun t =>
    ⟨_, above_mono (pump t) (ole_coord (xle_refl _) j) (by omega)⟩
  have forward : ∀ s, q' + 1 + s ≤ m + 1 → Unb A B j (g (q' + 1 + s)) := by
    intro s
    induction s with
    | zero => intro _; rw [← eq]; exact unbc
    | succ s ih =>
      intro le'
      obtain ⟨e, mem, src, dst, _⟩ := edge (q' + 1 + s) (by omega)
      have := unb_edge mem (B := B) (j := j) (by rw [src]; exact ih (by omega))
      rwa [dst] at this
  have := forward (m + 1 - (q' + 1)) (by omega)
  rwa [Nat.add_sub_cancel' le, gK] at this

private theorem unb_of_tagged (hA : ∀ e ∈ A, Enabled e (B e.src)) {j : Bool} {v : Fin n}
    (h : tagged A B j v = true) : Unb A B j v := by
  obtain ⟨u, hu, path⟩ :=
    flag_origin (f := fun k v => fetchB (marks A (improved A B j) k) v = true)
    (mark_step A _) n v h
  simp only [marks, fetchB_ofFn] at hu
  exact unb_path path (unb_of_improved hA hu)

/-- Completeness of the closure: every label of the result, infinity tags included, is
dominated by a join-closed family that contains the start and is closed under the
guarded transfers of `A`. -/
theorem den_maxPlus_subset (hA : ∀ e ∈ A, Enabled e (B e.src))
    (hjoin : ∀ v, ∀ u ∈ D v, ∀ u' ∈ D v, u ⊔ u' ∈ D v)
    (hmove : ∀ e ∈ A, ∀ u ∈ D e.src, e.a ≤ u → u - e.a + e.b ∈ D e.dst)
    (hB : ∀ v, Den B v ⊆ Low D v) (v : Fin n) : Den (maxPlus A B) v ⊆ Low D v := by
  have layers := den_layer_subset hA hjoin hmove hB
  rintro x ⟨U', eq, h1, h2⟩
  rw [maxPlus_apply] at eq
  cases hl : layer A B n v with
  | none => rw [hl] at eq; cases eq
  | some U =>
    rw [hl] at eq
    cases eq
    have one : ∀ j t, ELe (.fin t) (bif tagged A B j v then .top else pick j U) →
        ∃ u ∈ D v, t ≤ pick j u := by
      intro j t h
      cases ht : tagged A B j v
      · rw [ht] at h
        exact coord_low (layers n v) hl h
      · obtain ⟨k, c, hc, hk⟩ := unb_of_tagged hA ht t
        cases hk' : layer A B k v with
        | none => rw [hk'] at hc; cases hc
        | some W =>
          rw [hk'] at hc
          simp only [coord, Option.map_some, Option.some.injEq] at hc
          subst hc
          exact coord_low (layers k v) hk' hk
    exact low_of_coords (hjoin v) (one false x.1 h1) (one true x.2 h2)

end Dom

end Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Ext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Ext

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.eleb' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.eleb

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ELe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ELe

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.emax' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.emax

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.eshift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.eshift

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_fin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_fin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_top' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_top

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ele_trans

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Label

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.pick' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.pick

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.XLe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.XLe

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xjoin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xjoin

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xmove' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xmove

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Enabled

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.LDen' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.LDen

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Den' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Den

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Low' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Low

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_refl

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_trans

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.enabled_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.enabled_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_mem_lden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_mem_lden

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_sup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_sup

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_down' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lden_down

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.coord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.coord

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.OLe' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.OLe

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Above' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.Above

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.arrive' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.arrive

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.relax' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.relax

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetchB' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetchB

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch_ofFn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch_ofFn

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetchB_ofFn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetchB_ofFn

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layers

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_zero

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_succ

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_relax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.xle_relax

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_le_relax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_le_relax

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_mono

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ARel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.ARel

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lastRounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.lastRounds

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.changed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.changed

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.improved' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.improved

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.improved_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.improved_apply

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.spread' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.spread

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.marks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.marks

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.tagged' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.tagged

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.table

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.maxPlus' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.maxPlus

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch_table' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.fetch_table

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.maxPlus_apply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.maxPlus_apply

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_le_maxPlus' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.layer_le_maxPlus

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.base_le_maxPlus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.base_le_maxPlus

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_le_maxPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.move_le_maxPlus

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.enabled_layer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.enabled_layer

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.den_layer_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.den_layer_subset

/-- info: 'Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.den_maxPlus_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.TwoCounterMaxPlus.den_maxPlus_subset
