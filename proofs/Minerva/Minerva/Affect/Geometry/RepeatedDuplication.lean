import Minerva.Affect.Geometry.DuplicationDescent
import Minerva.Affect.Geometry.FrameAction
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin

/-!
Repeated adjacent copying on complete Boolean truth tables over a three-letter
commutative unital magma. Every slot uses the same multiplication. One-copy
observations detect neither labelled associativity nor equality of the two
four-copy shapes up to permutation.
-/

namespace Minerva.Affect.Geometry.Cube.RepeatedDuplication

open VertexDescent

inductive Letter where
  | e | a | b
  deriving DecidableEq

namespace Letter

instance instFintype : Fintype Letter where
  elems := {.e, .a, .b}
  complete x := by cases x <;> simp

/-- Two nonunits multiply to the unit. -/
def mul : Letter → Letter → Letter
  | .e, y => y
  | x, .e => x
  | _, _ => .e

@[simp] theorem mul_left_unit (x : Letter) : mul .e x = x := rfl

@[simp] theorem mul_right_unit (x : Letter) : mul x .e = x := by cases x <;> rfl

theorem mul_comm (x y : Letter) : mul x y = mul y x := by cases x <;> cases y <;> rfl

end Letter

abbrev Args (n : ℕ) := Fin n → Letter
abbrev Table (n : ℕ) := Args n → Bool

/-- The same argument contraction duplicates any slot of any complete table. -/
def duplicate {n : ℕ} (i : Fin n) (h : Table n) : Table (n + 1) :=
  fun x => h (Fin.contractNth i.castSucc Letter.mul x)

/-- Discard one slot by setting its argument to the unit. -/
def discard {n : ℕ} (j : Fin (n + 1)) (h : Table (n + 1)) : Table n :=
  fun x => h (j.insertNth (α := fun _ => Letter) .e x)

private theorem skip_agrees {n : ℕ} (i j : Fin n) (hne : j ≠ i) :
    i.castSucc.succAbove j = i.succ.succAbove j := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_of_lt_succ _ _ (Nat.succ_lt_succ h)]

/-- Both returns hold on the entire input truth table, with arbitrary values
of every surrounding argument. -/
theorem both_splits {n : ℕ} (i : Fin n) (h : Table n) :
    discard i.castSucc (duplicate i h) = h ∧ discard i.succ (duplicate i h) = h := by
  constructor <;> funext x <;> apply congrArg h <;> funext j
  · by_cases same : j = i
    · subst j
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.insertNth_apply_same,
        ← Fin.succAbove_castSucc_self i, Fin.insertNth_apply_succAbove, Letter.mul_left_unit]
    · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun eq => same (Fin.ext eq.symm)),
        Fin.insertNth_apply_succAbove]
  · by_cases same : j = i
    · subst j
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.insertNth_apply_same,
        ← Fin.succAbove_succ_self i, Fin.insertNth_apply_succAbove, Letter.mul_right_unit]
    · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun eq => same (Fin.ext eq.symm)),
        skip_agrees _ _ same, Fin.insertNth_apply_succAbove]

/-- Relabel the old argument named j by the new name π j. -/
def relabel {n : ℕ} (π : Chamber n) (h : Table n) : Table n := fun x => h (x ∘ π)

theorem relabel_id {n : ℕ} (h : Table n) : relabel (Equiv.refl _) h = h := rfl

theorem relabel_comp {n : ℕ} (π ρ : Chamber n) (h : Table n) :
    relabel ρ (relabel π h) = relabel (π.trans ρ) h := rfl

theorem copy_symmetry {n : ℕ} (i : Fin n) (h : Table n) :
    relabel (Equiv.swap i.castSucc i.succ) (duplicate i h) = duplicate i h := by
  funext x
  apply congrArg h
  funext j
  by_cases same : j = i
  · subst j
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Letter.mul_comm]
  · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun eq => same (Fin.ext eq.symm)),
      Fin.contractNth_apply_of_ne _ _ _ _ (fun eq => same (Fin.ext eq.symm))]
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)
      ((skip_agrees i j same).symm ▸ Fin.succAbove_ne i.succ j))

/-- One surviving argument can take any value. All other arguments are units. -/
def oneCopy {n : ℕ} (i : Fin n) (h : Table n) : Letter → Bool :=
  fun t => h (fun k => if k = i then t else .e)

/-- A single surviving output follows its actual coordinate provenance through
a duplication, independently of all other slots and of the table. -/
theorem oneCopy_duplicate {n : ℕ} (i : Fin n) (k : Fin (n + 1)) (h : Table n) :
    oneCopy k (duplicate i h) = oneCopy (i.predAbove k) h := by
  funext t
  apply congrArg h
  funext j
  by_cases same : j = i
  · subst j
    rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]
    have different : i.castSucc ≠ i.succ := Fin.ne_of_lt i.castSucc_lt_succ
    by_cases hl : k = i.castSucc
    · subst k
      simp [different.symm]
    by_cases hr : k = i.succ
    · subst k
      simp [different]
    have old : i ≠ i.predAbove k := by
      intro eq
      apply hr
      calc k = i.castSucc.succAbove (i.predAbove k) := (Fin.succAbove_predAbove hl).symm
           _ = i.succ := by rw [← eq, Fin.succAbove_castSucc_self]
    simp [Ne.symm hl, Ne.symm hr, old]
  · rw [Fin.contractNth_apply_of_ne _ _ _ _ (fun eq => same (Fin.ext eq.symm))]
    have corresponds : i.castSucc.succAbove j = k ↔ j = i.predAbove k := by
      constructor
      · rintro rfl
        exact (Fin.predAbove_succAbove i j).symm
      · intro eq
        have ne : k ≠ i.castSucc := by
          rintro rfl
          exact same (eq.trans (Fin.predAbove_castSucc_self i))
        rw [eq, Fin.succAbove_predAbove ne]
    simp only [corresponds]

def unary (h : Letter → Bool) : Table 1 := fun x => h (x 0)

def leftTriple (h : Letter → Bool) : Table 3 := duplicate 0 (duplicate 0 (unary h))

def rightTriple (h : Letter → Bool) : Table 3 := duplicate 1 (duplicate 0 (unary h))

def balanced (h : Letter → Bool) : Table 4 := duplicate 2 (leftTriple h)

def comb (h : Letter → Bool) : Table 4 := duplicate 0 (leftTriple h)

theorem triple_formulas (h : Letter → Bool) (x : Args 3) :
    leftTriple h x = h (Letter.mul (Letter.mul (x 0) (x 1)) (x 2)) ∧
    rightTriple h x = h (Letter.mul (x 0) (Letter.mul (x 1) (x 2))) := ⟨rfl, rfl⟩

theorem four_formulas (h : Letter → Bool) (x : Args 4) :
    balanced h x = h (Letter.mul (Letter.mul (x 0) (x 1)) (Letter.mul (x 2) (x 3))) ∧
    comb h x = h (Letter.mul (Letter.mul (Letter.mul (x 0) (x 1)) (x 2)) (x 3)) := ⟨rfl, rfl⟩

/-- Single-copy observations return the original unary table after every
finite history of adjacent duplications, of any depth. -/
inductive Copies (h : Letter → Bool) : {n : ℕ} → Table n → Prop where
  | input : Copies h (unary h)
  | duplicate {n : ℕ} {f : Table n} (previous : Copies h f) (i : Fin n) :
      Copies h (RepeatedDuplication.duplicate i f)

theorem Copies.all_returns {n : ℕ} {h : Letter → Bool} {f : Table n}
    (copies : Copies h f) (i : Fin n) : oneCopy i f = h := by
  induction copies with
  | input => have eq : i = 0 := Subsingleton.elim _ _; subst i; rfl
  | duplicate previous j ih => exact (oneCopy_duplicate j i _).trans (ih _)

theorem triple_and_four_returns (h : Letter → Bool) :
    (∀ i, oneCopy i (leftTriple h) = h ∧ oneCopy i (rightTriple h) = h) ∧
    (∀ i, oneCopy i (balanced h) = h ∧ oneCopy i (comb h) = h) := by
  have two := (Copies.input (h := h)).duplicate 0
  have left := two.duplicate 0
  exact ⟨fun i => ⟨left.all_returns i, (two.duplicate 1).all_returns i⟩,
    fun i => ⟨(left.duplicate 2).all_returns i, (left.duplicate 0).all_returns i⟩⟩

/-- A labelled triple distinguishes the two routes at (a,a,b). -/
def acceptsA (x : Letter) : Bool := decide (x = .a)

theorem labelled_triple_disagreement : leftTriple acceptsA ≠ rightTriple acceptsA := by
  intro same
  have impossible : false = true := congrFun same ![.a, .a, .b]
  cases impossible

theorem triple_reverse (h : Letter → Bool) :
    relabel (Equiv.swap (0 : Fin 3) 2) (leftTriple h) = rightTriple h := by
  funext x
  change h (Letter.mul (Letter.mul (x 2) (x 1)) (x 0)) =
    h (Letter.mul (x 0) (Letter.mul (x 1) (x 2)))
  rw [Letter.mul_comm (x 2) (x 1), Letter.mul_comm _ (x 0)]

/-- Accepted assignments whose argument i is fixed to b. -/
def FixedAxis {n : ℕ} (h : Table n) (i : Fin n) :=
  {x : Args n // x i = .b ∧ h x = true}

instance instFintypeFixedAxis {n : ℕ} (h : Table n) (i : Fin n) : Fintype (FixedAxis h i) :=
  inferInstanceAs (Fintype {x : Args n // x i = .b ∧ h x = true})

/-- Relabelling bijects the actual fixed-axis completions. -/
def fixedAxisEquiv {n : ℕ} (π : Chamber n) (h : Table n) (i : Fin n) :
    FixedAxis (relabel π h) (π i) ≃ FixedAxis h i where
  toFun x := ⟨x.1 ∘ π, x.2⟩
  invFun x := ⟨x.1 ∘ π.symm, by simpa [Function.comp_def, relabel] using x.2⟩
  left_inv x := Subtype.ext (funext fun j => by simp)
  right_inv x := Subtype.ext (funext fun j => by simp)

/-- These eight counts inspect only the 81 assignments, never the space of
all Boolean functions on those assignments. -/
theorem fixed_axis_counts : ∀ i : Fin 4,
    Fintype.card (FixedAxis (balanced acceptsA) i) = 4 ∧
    Fintype.card (FixedAxis (comb acceptsA) i) = ![6, 6, 4, 0] i := by
  decide +kernel

/-- Even freely renaming every output fails to identify the two four-copy
tables. The comb has an empty last slice and every balanced slice has size 4. -/
theorem four_copy_separation (π : Chamber 4) : relabel π (balanced acceptsA) ≠ comb acceptsA := by
  intro same
  have cardinal := Fintype.card_congr (fixedAxisEquiv π (balanced acceptsA) (π.symm 3))
  rw [same, Equiv.apply_symm_apply, (fixed_axis_counts 3).2, (fixed_axis_counts _).1] at cardinal
  exact absurd cardinal (by decide)

/-- The combined one-copy observation retains the complete unary function
on each named axis. -/
def observations {n : ℕ} (f : Table n) := fun i => oneCopy i f

/-- The combined observations compare exactly the assignments with every
argument outside one chosen axis equal to the unit. This includes the empty
observation family at arity zero. -/
theorem observations_eq_iff {n : ℕ} (f g : Table n) :
    observations f = observations g ↔
      ∀ x : Args n, (∃ i, ∀ j, j ≠ i → x j = .e) → f x = g x := by
  constructor
  · rintro same x ⟨i, outside⟩
    have recover : (fun j => if j = i then x i else Letter.e) = x := by
      funext j
      by_cases eq : j = i
      · simp [eq]
      · simp [eq, outside j eq]
    exact (congrArg f recover.symm).trans
      ((congrFun (congrFun same i) (x i)).trans (congrArg g recover))
  · intro agree
    funext i t
    exact agree _ ⟨i, fun j hj => if_neg hj⟩

/-- Joint determination on the full truth-table carrier holds exactly at
arity one. At higher arity even a two-axis interaction escapes all returns. -/
theorem observations_injective_iff (n : ℕ) :
    Function.Injective (@observations n) ↔ n = 1 := by
  cases n with
  | zero =>
    constructor
    · intro separates
      have same : observations (fun _ : Args 0 => true) = observations (fun _ => false) :=
        funext fun i => i.elim0
      have impossible : true = false := congrFun (separates same) (fun i => i.elim0)
      cases impossible
    · intro impossible; cases impossible
  | succ n =>
    cases n with
    | zero =>
      refine ⟨fun _ => rfl, fun _ f g same => ?_⟩
      funext x
      exact (observations_eq_iff f g).1 same x
        ⟨0, fun j neq => (neq (Fin.ext (by omega))).elim⟩
    | succ n =>
      constructor
      · intro separates
        let hidden : Table (n + 2) := fun x => decide (x 0 = .a ∧ x 1 = .a)
        have same : observations hidden = observations (fun _ => false) := by
          funext i t
          by_cases zero : i = 0
          · subst i
            simp [observations, oneCopy, hidden]
          · simp [observations, oneCopy, hidden, Ne.symm zero]
        have impossible : true = false := congrFun (separates same) (fun _ => .a)
        cases impossible
      · omega

/-- On any admitted carrier whose one-copy observations jointly determine
its tables, any two copying histories from the same unary input agree. -/
theorem Copies.eq_of_injOn {n : ℕ} {S : Set (Table n)} {h : Letter → Bool}
    {f g : Table n} (separates : Set.InjOn observations S) (hf : f ∈ S) (hg : g ∈ S)
    (left : Copies h f) (right : Copies h g) : f = g :=
  separates hf hg (funext fun i => (left.all_returns i).trans (right.all_returns i).symm)

/-- Chart parity is computed from the inversion pairs of the named order. -/
def parity {n : ℕ} (p : Chamber n) : Bool :=
  decide ((Finset.univ.filter (fun ij : Fin n × Fin n =>
    ij.1 < ij.2 ∧ p ij.2 < p ij.1)).card % 2 = 1)

/-- At each argument retain the full base-indexed spelling, using the same
dependent word as the two-copy descent model. -/
abbrev Words (n : ℕ) (b : Bool) := Args n → DuplicationDescent.Word b
abbrev Value (n : ℕ) := (b : Bool) × Words n b

def encode {n : ℕ} (p : Chamber n) (seed : Bool) (h : Table n) : Value n :=
  ⟨seed ^^ parity p, fun x => DuplicationDescent.Word.encode _ (relabel p.symm h x)⟩

def decode {n : ℕ} (p : Chamber n) (x : Value n) : Table n :=
  relabel p (fun t => (x.2 t).token)

theorem decode_encode {n : ℕ} (p : Chamber n) (seed : Bool) (h : Table n) :
    decode p (encode p seed h) = h := by
  funext x
  change h ((x ∘ p) ∘ p.symm) = h x
  simp [Function.comp_def]

theorem encode_decode {n : ℕ} (p : Chamber n) (x : Value n) :
    encode p (x.1 ^^ parity p) (decode p x) = x := by
  rcases x with ⟨b, w⟩
  have spelled (t : Args n) : DuplicationDescent.Word.encode b (w t).token = w t := by
    rcases w t with ⟨token, word, rfl⟩
    rfl
  unfold encode relabel
  dsimp only
  rw [show ((b ^^ parity p) ^^ parity p) = b by cases b <;> cases parity p <;> rfl]
  apply congrArg (Sigma.mk b)
  funext t
  have cancel : (t ∘ p.symm) ∘ p = t := by ext; simp
  change DuplicationDescent.Word.encode b (w ((t ∘ p.symm) ∘ p)).token = w t
  rw [cancel, spelled]

/-- The base changes by the two chart parities. The semantic map acts on the
decoded whole truth table, and its output is spelled over that new base. -/
def transfer {n m : ℕ} (p : Chamber n) (q : Chamber m) (F : Table n → Table m) :
    DependentMap (Words n) (Words m) where
  base b := b ^^ parity p ^^ parity q
  fiber b w := (encode q (b ^^ parity p) (F (decode p ⟨b, w⟩))).2

theorem transfer_encode {n m : ℕ} (p : Chamber n) (q : Chamber m) (F : Table n → Table m)
    (seed : Bool) (h : Table n) :
    transfer p q F (encode p seed h) = encode q seed (F h) := by
  change encode q ((seed ^^ parity p) ^^ parity p) (F (decode p (encode p seed h))) = _
  rw [decode_encode, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Every crossing between two charts is reversible on the entire dependent
value, including a supplied spelling. -/
theorem crossing_round_trip {n : ℕ} (p q : Chamber n) (x : Value n) :
    transfer q p id (transfer p q id x) = x := by
  have represented := encode_decode p x
  calc
    _ = transfer q p id (transfer p q id (encode p (x.1 ^^ parity p) (decode p x))) :=
      congrArg (fun z : Value n => transfer q p id (transfer p q id z)) represented.symm
    _ = x := by rw [transfer_encode, transfer_encode]; exact represented

/-- On the body diagonal all chambers contain both endpoints. Allowing every
ordered crossing supplies a connected chart graph, including every adjacent swap. -/
def system (n : ℕ) : System n where
  Base _ := Bool
  Fiber _ := Words n
  Edge _ _ := Unit
  cross {p q} _ := transfer p q id

private theorem contains_diagonal {n : ℕ} (p : Chamber n) (i : Fin 2) :
    Contains p (bodyDiagonal n i) := by
  by_cases zero : i.val = 0
  · refine ⟨0, funext fun j => ?_⟩
    change decide ((p.symm j).val < 0) = decide (0 < i.val)
    simp [zero]
  · refine ⟨Fin.last n, funext fun j => ?_⟩
    change decide ((p.symm j).val < n) = decide (0 < i.val)
    simp [(p.symm j).isLt, Nat.pos_of_ne_zero zero]

/-- The full Boolean base and the semantic truth table form a frame token at
every chart. The inverse retains the supplied seed as well as every table entry. -/
def frames (n : ℕ) : Frames (system n) (Bool × Table n) where
  encode p := {
    toFun := fun x => encode p x.1 x.2
    invFun := fun x => (x.1 ^^ parity p, decode p x)
    left_inv := fun ⟨b, h⟩ => Prod.ext
      (by change ((b ^^ parity p) ^^ parity p) = b; cases b <;> cases parity p <;> rfl)
      (decode_encode p b h)
    right_inv := encode_decode p }
  crossing := fun {p q} _ x => transfer_encode p q id x.1 x.2

abbrev root {n : ℕ} (r : Chamber n) (seed : Bool) (h : Table n) : Root (system n) :=
  (frames n).root r (seed, h)

abbrev Family {n : ℕ} (r : Chamber n) (seed : Bool) (h : Table n) :=
  Selected (system n) (bodyDiagonal n) (root r seed h)

def selected {n : ℕ} (r : Chamber n) (seed : Bool) (h : Table n) : Family r seed h :=
  (frames n).selected (contains_diagonal r) (seed, h)

/-- An arbitrary selected input agrees with its encoded root at every
incidence, by its actual crossing and anchoring equations. -/
theorem value_eq_encode {n : ℕ} {r : Chamber n} {seed : Bool} {h : Table n}
    (Z : Family r seed h) (i : Fin 2) (q : Chamber n) (hq : Contains q (bodyDiagonal n i)) :
    Z.value i q hq = encode q seed h := by
  have e := Z.edge i r q () (Z.rootContains i) hq
  exact e.symm.trans ((congrArg (transfer r q id) (Z.anchored i)).trans
    (transfer_encode r q id seed h))

def axisMap {n m : ℕ} (axes : Fin m → Fin n) : Map n m := fun j => .axis (axes j)

/-- Any named lookup works on a body diagonal. The scheme checks its
candidate on the supplied selection, with a separate global root transfer. -/
def diagonalStep {n m : ℕ} (axes : Fin m → Fin n) (lookup : Chamber m → Chamber n)
    (F : Table n → Table m) {r : Chamber n} (r' : Chamber m) {seed : Bool} {h : Table n}
    (Z : Family r seed h) :
    Step (axisMap axes) (bodyDiagonal m) (root r' seed (F h)) Z := by
  let H : Scheme (system n) (system m) (axisMap axes) (bodyDiagonal n) (bodyDiagonal m)
      (root r seed h) (root r' seed (F h)) := {
    geometry := rfl
    chart := lookup
    cover := fun i q _ => contains_diagonal (lookup q) i
    transfer := fun q => transfer (lookup q) q F
    rootContains := contains_diagonal r'
    rootMap := transfer r r' F
    rootImage := transfer_encode r r' F seed h }
  have candidate i q hq : H.candidate Z i q hq = encode q seed (F h) := by
    change transfer (lookup q) q F (Z.value i (lookup q) _) = _
    rw [value_eq_encode, transfer_encode]
  exact ⟨H, {
    edge := fun i p q _ hp hq =>
      (congrArg (transfer p q id) (candidate i p hp)).trans
        ((transfer_encode p q id seed (F h)).trans (candidate i q hq).symm)
    anchored := fun i => (candidate i r' _).trans H.rootImage.symm }⟩

/-- Delete the later of the two copies in the supplied target order. Skipping
that position and renumbering past its axis yields the first-occurrence order. -/
def firstOccurrence {n : ℕ} (i : Fin n) (q : Chamber (n + 1)) : Chamber n :=
  let later := if q.symm i.castSucc < q.symm i.succ then i.succ else i.castSucc
  let restrictOrder := q.subtypeEquiv (p := fun j => j ≠ q.symm later) (q := fun j => j ≠ later)
    (fun _ => not_congr q.eq_symm_apply)
  ((finSuccAboveEquiv (q.symm later)).trans restrictOrder).trans (finSuccAboveEquiv later).symm

/-- The source may be any actual selected intermediate. The target is rooted
at the increasing order of the new output names. -/
def copyStep {n : ℕ} (i : Fin n) {r : Chamber n} {seed : Bool} {h : Table n}
    (Z : Family r seed h) :
    Step (axisMap i.predAbove) (bodyDiagonal (n + 1))
      (root (Equiv.refl _) seed (duplicate i h)) Z :=
  diagonalStep i.predAbove (firstOccurrence i) (duplicate i) (Equiv.refl _) Z

/-- Read the lookup retained by each checked step on all six labelled
three-copy charts. The two branches consume the same actual source selection. -/
theorem first_occurrence_triple {r : Chamber 2} {seed : Bool} {h : Table 2} (Z : Family r seed h) :
    ∀ q : Chamber 3, (copyStep 0 Z).witness.chart q = DuplicationDescent.firstOccurrence q ∧
      (copyStep 1 Z).witness.chart q =
        (if q 0 = 0 then DuplicationDescent.order01 else DuplicationDescent.order10) := by
  dsimp only [copyStep, diagonalStep]
  decide +kernel

/-- Literal exchange relabels the distinguished order as well as the table. -/
def relabelStep {n : ℕ} (π : Chamber n) {r : Chamber n} {seed : Bool} {h : Table n}
    (Z : Family r seed h) :
    Step (axisMap π.symm) (bodyDiagonal n) (root (r.trans π) seed (relabel π h)) Z :=
  diagonalStep π.symm (fun q => q.trans π.symm) (relabel π) (r.trans π) Z

/-- Discard one named argument. On these endpoints every source-chart lift
covers its requested incidence, so the two returns can use independent lifts. -/
def discardStep {n : ℕ} (j : Fin (n + 1)) (lookup : Chamber n → Chamber (n + 1))
    (out : Chamber n) {r : Chamber (n + 1)} {seed : Bool} {h : Table (n + 1)}
    (Z : Family r seed h) :
    Step (axisMap j.succAbove) (bodyDiagonal n) (root out seed (discard j h)) Z :=
  diagonalStep j.succAbove lookup (discard j) out Z

/-- Each one-copy projection visits the source chart starting at its own kept
axis. Its root map still starts at the actual retained source root. -/
def keepStep {n : ℕ} (i : Fin n) {r : Chamber n} {seed : Bool} {h : Table n}
    (Z : Family r seed h) :
    Step (axisMap (fun _ : Fin 1 => i)) (bodyDiagonal 1)
      (root (Equiv.refl _) seed (unary (oneCopy i h))) Z :=
  diagonalStep _ (fun _ => i.cycleRange.symm) (fun g => unary (oneCopy i g)) (Equiv.refl _) Z

/-- Both triple paths have the same named coordinate table. Extending their
common left intermediate by the last or first copy also has the same table. -/
theorem repeated_coordinate_tables :
    let d : Map 1 2 := axisMap (0 : Fin 1).predAbove
    let l : Map 2 3 := axisMap (0 : Fin 2).predAbove
    let r : Map 2 3 := axisMap (1 : Fin 2).predAbove
    d.comp l = d.comp r ∧
      (d.comp l).comp (axisMap (2 : Fin 3).predAbove) =
      (d.comp l).comp (axisMap (0 : Fin 3).predAbove) := by
  decide +kernel

abbrev Rooted (n : ℕ) := (r : Root (system n)) × Selected (system n) (bodyDiagonal n) r

private theorem packed_eq {n : ℕ} {r : Chamber n} {seed : Bool} {f g : Table n} (eq : f = g)
    (X : Family r seed f) (Y : Family r seed g) : (⟨_, X⟩ : Rooted n) = ⟨_, Y⟩ := by
  subst g
  apply congrArg (Sigma.mk _)
  exact Selected.ext fun j p hp => (value_eq_encode X j p hp).trans (value_eq_encode Y j p hp).symm

/-- Both splits recover every chart value, its spelling and the original root
in every arity. Both checked projections take the same actual copied section. -/
theorem both_selected_splits {n : ℕ} (i : Fin n) {r : Chamber n} {seed : Bool} {h : Table n}
    (Z : Family r seed h) (first second : Chamber n → Chamber (n + 1)) :
    let middle := (copyStep i Z).target
    (⟨_, (discardStep i.castSucc first r middle).target⟩ : Rooted n) = ⟨_, Z⟩ ∧
    (⟨_, (discardStep i.succ second r middle).target⟩ : Rooted n) = ⟨_, Z⟩ :=
  ⟨packed_eq (both_splits i h).1 _ Z, packed_eq (both_splits i h).2 _ Z⟩

/-- The stepped return recovers the entire original rooted selection, even
when the kept axis is read at a different lifted chart. -/
theorem selected_one_copy_returns {n : ℕ} {h : Letter → Bool} {g : Table n}
    {seed : Bool} {r : Chamber n} (copies : Copies h g) (i : Fin n)
    (Z : Family r seed g) (source : Family (Equiv.refl _) seed (unary h)) :
    (⟨_, (keepStep i Z).target⟩ : Rooted 1) = ⟨_, source⟩ :=
  packed_eq (congrArg unary (copies.all_returns i)) (keepStep i Z).target source

/-- At the common increasing root the two checked triple steps agree on the
base and disagree in the stored dependent value. Both consume the same input. -/
theorem triple_selected_separation {seed : Bool}
    (Z : Family (Equiv.refl _) seed (duplicate 0 (unary acceptsA))) (i : Fin 2) :
    let q : Chamber 3 := Equiv.refl _
    let l := (copyStep 0 Z).target.value i q (contains_diagonal q i)
    let r := (copyStep 1 Z).target.value i q (contains_diagonal q i)
    l.1 = r.1 ∧ l ≠ r := by
  dsimp only
  rw [value_eq_encode, value_eq_encode]
  refine ⟨rfl, fun e => labelled_triple_disagreement ?_⟩
  simpa only [decode_encode, leftTriple, rightTriple] using congrArg (decode (Equiv.refl (Fin 3))) e

/-- Start at one actual selected triple. Copy its last or first argument,
then act on the balanced output by any permutation. At *every* common named
chart (in particular the increasing root), their full dependent values differ
over the same base. The permutation step retains its literally moved root. -/
theorem four_selected_separation {seed : Bool}
    (Z : Family (Equiv.refl _) seed (leftTriple acceptsA)) (π : Chamber 4)
    (i : Fin 2) (q : Chamber 4) (hq : Contains q (bodyDiagonal 4 i)) :
    let b := (relabelStep π (copyStep 2 Z).target).target.value i q hq
    let c := (copyStep 0 Z).target.value i q hq
    b.1 = c.1 ∧ b ≠ c := by
  dsimp only
  rw [value_eq_encode, value_eq_encode]
  refine ⟨rfl, fun e => four_copy_separation π ?_⟩
  simpa only [decode_encode, balanced, comb] using congrArg (decode q) e

end Minerva.Affect.Geometry.Cube.RepeatedDuplication

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.instFintype' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.instFintype

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_left_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_left_unit

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_right_unit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_right_unit

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Letter.mul_comm

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Args' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Args

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Table' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Table

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.duplicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.duplicate

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.discard' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.discard

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.both_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.both_splits

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel_id' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel_id

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel_comp' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabel_comp

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.copy_symmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.copy_symmetry

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.oneCopy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.oneCopy

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.oneCopy_duplicate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.oneCopy_duplicate

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.unary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.unary

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.leftTriple' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.leftTriple

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.rightTriple' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.rightTriple

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.balanced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.balanced

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.comb' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.comb

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_formulas' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_formulas

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_formulas' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_formulas

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies.all_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies.all_returns

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_and_four_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_and_four_returns

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.acceptsA' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.acceptsA

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.labelled_triple_disagreement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.labelled_triple_disagreement

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_reverse

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.FixedAxis' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.FixedAxis

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.instFintypeFixedAxis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.instFintypeFixedAxis

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.fixedAxisEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.fixedAxisEquiv

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.fixed_axis_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.fixed_axis_counts

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_copy_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_copy_separation

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations_eq_iff

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations_injective_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.observations_injective_iff

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies.eq_of_injOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Copies.eq_of_injOn

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.parity

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Words' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Words

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Value' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Value

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.encode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.decode' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.decode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.decode_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.decode_encode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.encode_decode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.encode_decode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.transfer

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.transfer_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.transfer_encode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.crossing_round_trip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.crossing_round_trip

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.system

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.frames

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.root

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Family

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.selected

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.value_eq_encode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.value_eq_encode

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.axisMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.axisMap

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.diagonalStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.diagonalStep

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.firstOccurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.firstOccurrence

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.first_occurrence_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.first_occurrence_triple

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.copyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.copyStep

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabelStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.relabelStep

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.discardStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.discardStep

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.keepStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.keepStep

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.repeated_coordinate_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.repeated_coordinate_tables

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.Rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.Rooted

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.both_selected_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.both_selected_splits

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.selected_one_copy_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.selected_one_copy_returns

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_selected_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.triple_selected_separation

/-- info: 'Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_selected_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.RepeatedDuplication.four_selected_separation
