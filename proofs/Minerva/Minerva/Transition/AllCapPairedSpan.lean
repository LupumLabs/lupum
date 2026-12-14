import Minerva.Transition.PricedWordSummary
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Monoid.OrderDual
import Mathlib.Algebra.Order.PUnit
import Mathlib.Algebra.Tropical.Basic

set_option autoImplicit false

/-!
# A paired-generator certificate for all-cap agreement

Both roots use the same typed priced table. Distinct private state spaces can
be embedded in this interface by disjoint union. Numeric generators use signed
max-plus weights with absence, while Boolean generators retain support and
terminal membership. Each coefficient or selector applies to both sides.
-/

namespace Minerva.Transition.AllCapPairedSpan

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory PricedWordSummary

universe i j k
variable {I : Interface.{i}} {p : Pricing I} {v : I.View}

/-- A supplied history at the shared starting view. Exposure and reasons
record earlier observations and are admitted as exact. -/
structure Root (I : Interface.{i}) (v : I.View) where
  endpoints : List (I.State v × Nat)
  exposure : Option Nat
  reasons : List I.Terminal

def Root.residual (X : Root I v) (cap : Nat) : Residual I v where
  history s amount := (s, amount) ∈ X.endpoints
  seen z := z ∈ X.reasons
  priorWithin := ∀ amount, X.exposure = some amount → amount ≤ cap

/-- The reason coordinates are exactly the labels in the roots and actual
rows, even if the ambient terminal type has additional inhabitants. -/
def reasonRegistry [Keys I] (T : Table p) (left right : Root I v) : List I.Terminal :=
  (left.reasons ++ right.reasons ++ T.views.flatMap fun w =>
    (T.states w).flatMap fun s => (T.commands w).flatMap fun a =>
      commandReasons T a s).eraseDups

private structure OrderedLabels (A : Type i) [DecidableEq A] [Hashable A] where
  reversed : List A
  seen : Std.HashSet A

private def OrderedLabels.push {A : Type i} [DecidableEq A] [Hashable A]
    (acc : OrderedLabels A) (label : A) : OrderedLabels A :=
  match acc.seen.contains label with
  | true => acc
  | false => ⟨label :: acc.reversed, acc.seen.insert label⟩

private theorem foldOrderedLabels_eq {A : Type i} [DecidableEq A] [Hashable A]
    (labels found : List A) (seen : Std.HashSet A) (same : ∀ z, seen.contains z = found.contains z) :
    (labels.foldl OrderedLabels.push ⟨found, seen⟩).reversed.reverse =
      List.eraseDupsBy.loop (· == ·) labels found := by
  induction labels generalizing found seen with
  | nil => rfl
  | cons label rest ih =>
    rw [List.foldl_cons, OrderedLabels.push, List.eraseDupsBy.loop, ← List.contains_eq_any_beq, ← same label]
    cases seen.contains label with
    | true => exact ih found seen same
    | false =>
      apply ih
      intro z
      rw [Std.HashSet.contains_insert, List.contains_cons, same z, Bool.beq_comm (a := label) (b := z)]

-- Stream cell labels in the registry's original state-major order.
private def reasonRegistryIndexed [Keys I] (T : Table p) (left right : Root I v) : List I.Terminal :=
  let initial := left.reasons.foldl OrderedLabels.push ⟨[], ∅⟩
  let initial := right.reasons.foldl OrderedLabels.push initial
  let result := T.views.foldl (fun acc w =>
    let commands := T.commands w
    (T.states w).foldl (fun acc s =>
      commands.foldl (fun acc a => (commandReasons T a s).foldl OrderedLabels.push acc) acc) acc) initial
  result.reversed.reverse

-- Preserve the ordered registry in the certificate type and its executable form.
@[csimp] private theorem reasonRegistry_eq_indexed : @reasonRegistry = @reasonRegistryIndexed := by
  funext I p v keys T left right
  unfold reasonRegistry reasonRegistryIndexed List.eraseDups List.eraseDupsBy
  rw [← foldOrderedLabels_eq _ [] ∅ (fun _ => Std.HashSet.contains_empty)]
  simp only [List.foldl_append, List.foldl_flatMap]

inductive Side where
  | left
  | right

abbrev NumericCoordinate (I : Interface.{i}) (w : I.View) :=
  Option (I.State w)

abbrev ReasonKey (I : Interface.{i}) (reasons : List I.Terminal) :=
  {z : I.Terminal // z ∈ reasons}

abbrev BooleanCoordinate (I : Interface.{i}) (reasons : List I.Terminal) (w : I.View) :=
  I.State w ⊕ ReasonKey I reasons

/-- The derivative expression has one coefficient per generator at the
target view, for each source generator and each declared reply. -/
structure SpanData (I : Interface.{i}) (Coordinate : I.View → Type i) (Value : Type)
    (rootView : I.View) where
  count : I.View → Nat
  generator : (w : I.View) → Fin (count w) → Side → Coordinate w → Value
  root : Fin (count rootView) → Value
  derivative : {w : I.View} → (a : I.Command w) → (r : I.Response a) →
    Fin (count w) → Fin (count (I.next r)) → Value

structure Certificate [Keys I] (T : Table p) (left right : Root I v) where
  numeric : SpanData I (NumericCoordinate I) (Option Int) v
  boolean : SpanData I (BooleanCoordinate I (reasonRegistry T left right)) Bool v

private def sumAt {A : Type j} {R : Type} [AddMonoid R] (indices : List A) (f : A → R) : R :=
  (indices.map f).sum

private def sumAtFold {A : Type j} {R : Type} [AddMonoid R] (indices : List A) (f : A → R) : R :=
  indices.foldl (fun total index => total + f index) 0

-- Fuse the executable sum and map while retaining the list sum for proofs.
@[csimp] private theorem sumAt_eq_fold : @sumAt = @sumAtFold := by
  funext A R _ indices f
  have fold (xs : List A) (seed : R) :
      xs.foldl (fun total index => total + f index) seed = seed + (xs.map f).sum := by
    induction xs generalizing seed with
    | nil => simp
    | cons a rest ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  simpa only [sumAt, sumAtFold, zero_add] using (fold indices 0).symm

@[simp] private theorem sumAt_nil {A : Type j} {R : Type} [AddMonoid R] (f : A → R) :
    sumAt [] f = 0 := rfl

@[simp] private theorem sumAt_cons {A : Type j} {R : Type} [AddMonoid R] (a : A)
    (as : List A) (f : A → R) : sumAt (a :: as) f = f a + sumAt as f := rfl

private theorem sumAt_congr {A : Type j} {R : Type} [AddMonoid R] (indices : List A)
    {f g : A → R} (h : ∀ a ∈ indices, f a = g a) : sumAt indices f = sumAt indices g :=
  congrArg List.sum (List.map_congr_left h)

private theorem sumAt_add {A : Type j} {R : Type} [AddCommMonoid R]
    (indices : List A) (f g : A → R) :
    sumAt indices (fun a => f a + g a) = sumAt indices f + sumAt indices g :=
  List.sum_map_add

private theorem sumAt_exchange {A : Type j} {B : Type k} {R : Type} [AddCommMonoid R]
    (as : List A) (bs : List B) (f : A → B → R) :
    sumAt as (fun a => sumAt bs (f a)) = sumAt bs (fun b => sumAt as (fun a => f a b)) := by
  induction as with
  | nil => simp [sumAt]
  | cons a as ih => simp only [sumAt_cons, sumAt_add, ih]

private theorem sumAt_mul_left {A : Type j} {R : Type} [Semiring R]
    (indices : List A) (c : R) (f : A → R) :
    sumAt indices (fun a => c * f a) = c * sumAt indices f :=
  List.sum_map_mul_left _ _ _

private theorem sumAt_mul_right {A : Type j} {R : Type} [Semiring R]
    (indices : List A) (c : R) (f : A → R) :
    sumAt indices (fun a => f a * c) = sumAt indices f * c :=
  List.sum_map_mul_right _ _ _

private theorem form_on_span {A : Type j} {B : Type k} {R : Type} [Semiring R]
    (as : List A) (bs : List B) (c : A → R) (g : A → B → R) (w : B → R) :
    sumAt bs (fun b => sumAt as (fun a => c a * g a b) * w b) =
    sumAt as (fun a => c a * sumAt bs (fun b => g a b * w b)) := by
  simp only [← sumAt_mul_right, mul_assoc]
  rw [sumAt_exchange bs as]
  simp only [sumAt_mul_left]

private theorem sumAt_map {A : Type j} {B : Type k} {R : Type} [AddMonoid R]
    (indices : List A) (key : A → B) (f : B → R) :
    sumAt (indices.map key) f = sumAt indices (fun s => f (key s)) := by
  simp [sumAt, Function.comp_def]

private structure LinearModel (I : Interface.{i}) [Keys I]
    (Coordinate : I.View → Type i) (R : Type) where
  coordinates : (w : I.View) → List (Coordinate w)
  complete : ∀ {w} (x : Coordinate w), x ∈ coordinates w
  matrix : {w u : I.View} → Summary I w u → Coordinate w → Coordinate u → R
  probes : (w : I.View) → List (Coordinate w → R)

section Span

variable [Keys I]
variable {C : I.View → Type i} {Raw R : Type} [Semiring R]
variable (M : LinearModel I C R) (decode : Raw → R) (G : SpanData I C Raw v)

private def LinearModel.observe (wgt : C v → R) (x : C v → R) : R :=
  sumAt (M.coordinates v) (fun k => x k * wgt k)

private def LinearModel.advance {w u : I.View} (rows : Summary I w u)
    (x : Side → C w → R) : Side → C u → R :=
  fun side target => M.observe (M.matrix rows · target) (x side)

private def observePrepared (entries : List (C v × R)) (x : C v → R) : R :=
  sumAt entries (fun (coord, coefficient) => x coord * coefficient)

private def observePair (entries : List (C v × R)) (x : Side → C v → R) : R × R :=
  (observePrepared entries (x .left), observePrepared entries (x .right))

private theorem observePrepared_eq (wgt x : C v → R) :
    observePrepared ((M.coordinates v).map fun coord => (coord, wgt coord)) x =
      M.observe wgt x :=
  sumAt_map ..

private theorem add_sum_of_mem {A : Type} [AddCommMonoid A] (idempotent : ∀ x : A, x + x = x)
    {x : A} {ys : List A} (present : x ∈ ys) : x + ys.sum = ys.sum := by
  induction ys with
  | nil => cases present
  | cons head tail ih =>
    rcases List.mem_cons.1 present with rfl | later
    · rw [List.sum_cons, ← add_assoc, idempotent]
    · rw [List.sum_cons, add_left_comm, ih later]

private theorem add_sums_of_terms {A : Type} [AddCommMonoid A] (idempotent : ∀ x : A, x + x = x)
    {xs ys : List A} (terms : ∀ x ∈ xs, x ≠ 0 → x ∈ ys) : xs.sum + ys.sum = ys.sum := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    rw [List.sum_cons, add_assoc, ih (fun x hit => terms x (List.mem_cons_of_mem _ hit))]
    by_cases empty : head = 0
    · simp [empty]
    · exact add_sum_of_mem idempotent (terms head List.mem_cons_self empty)

private theorem sums_eq_of_terms {A : Type} [AddCommMonoid A] (idempotent : ∀ x : A, x + x = x)
    {xs ys : List A} (terms : ∀ x, x ≠ 0 → (x ∈ xs ↔ x ∈ ys)) : xs.sum = ys.sum := by
  calc
    xs.sum = ys.sum + xs.sum := (add_sums_of_terms idempotent (fun x h nz => (terms x nz).2 h)).symm
    _ = xs.sum + ys.sum := add_comm ..
    _ = ys.sum := add_sums_of_terms idempotent (fun x h nz => (terms x nz).1 h)

private theorem observeSparse_eq (idempotent : ∀ x : R, x + x = x) (entries : List (C v × R))
    (wgt x : C v → R)
    (exact : ∀ source c, c ≠ 0 → ((source, c) ∈ entries ↔ wgt source = c)) :
    observePrepared entries x = M.observe wgt x := by
  unfold observePrepared LinearModel.observe sumAt
  apply sums_eq_of_terms idempotent
  intro total present
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨source, c⟩, hit, rfl⟩
    have nz : c ≠ 0 := fun null => present (by simp [null])
    exact ⟨source, M.complete source, by rw [(exact source c nz).1 hit]⟩
  · rintro ⟨source, _, rfl⟩
    have nz : wgt source ≠ 0 := fun null => present (by simp [null])
    exact ⟨(source, wgt source), (exact source (wgt source) nz).2 rfl, rfl⟩

private def generatorAt (w : I.View) (g : Fin (G.count w)) : Side → C w → R :=
  fun side coord => decode (G.generator w g side coord)

private noncomputable def expand (w : I.View) (coeff : Fin (G.count w) → R) : Side → C w → R :=
  fun side coord => sumAt (List.finRange (G.count w))
    (fun g => coeff g * generatorAt decode G w g side coord)

private def containsPair (w : I.View) (x : Side → C w → R) : Prop :=
  ∃ coeff, expand decode G w coeff = x

private def SpanValid (T : Table p) (initial : Side → C v → R) : Prop :=
  expand decode G v (decode ∘ G.root) = initial ∧
  ∀ w g,
    (∀ wgt ∈ M.probes w, M.observe wgt (generatorAt decode G w g .left) =
      M.observe wgt (generatorAt decode G w g .right)) ∧
    (∀ (a : I.Command w) (r : I.Response a),
      M.advance (Summary.edge T a r) (generatorAt decode G w g) =
        expand decode G (I.next r) (decode ∘ G.derivative a r g))

variable {T : Table p}

private theorem SpanValid.initial_pair {initial : Side → C v → R}
    (h : SpanValid M decode G T initial) : containsPair decode G v initial :=
  ⟨decode ∘ G.root, h.1⟩

private theorem SpanValid.advance_pair {initial : Side → C v → R}
    (h : SpanValid M decode G T initial) {w : I.View} {x : Side → C w → R}
    (hx : containsPair decode G w x) (a : I.Command w) (r : I.Response a) :
    containsPair decode G (I.next r) (M.advance (Summary.edge T a r) x) := by
  obtain ⟨coeff, rfl⟩ := hx
  refine ⟨fun g => sumAt (List.finRange (G.count w))
    (fun j => coeff j * decode (G.derivative a r j g)), ?_⟩
  funext side target
  unfold expand LinearModel.advance LinearModel.observe
  rw [form_on_span, form_on_span]
  apply sumAt_congr
  intro g _
  congr 1
  exact (congrFun (congrFun ((h.2 w g).2 a r) side) target).symm

private theorem SpanValid.observe_pair {initial : Side → C v → R}
    (h : SpanValid M decode G T initial) {w : I.View} {x : Side → C w → R}
    (hx : containsPair decode G w x) {wgt : C w → R} (hw : wgt ∈ M.probes w) :
    M.observe wgt (x .left) = M.observe wgt (x .right) := by
  obtain ⟨coeff, rfl⟩ := hx
  unfold LinearModel.observe expand
  rw [form_on_span, form_on_span]
  apply sumAt_congr
  intro g _
  congr 1
  exact (h.2 w g).1 wgt hw

variable [DecidableEq R]

-- Zero is semiring absence, so a present integer zero remains an entry.
private def prepareCoefficientRow {n : Nat} (indices : List (Fin n)) (coeff : Fin n → R) :
    List (Fin n × R) :=
  indices.filterMap fun g =>
    let amount := coeff g
    if amount = 0 then none else some (g, amount)

private theorem coefficientRow_sum {n : Nat} (indices : List (Fin n)) (coeff x : Fin n → R) :
    sumAt (prepareCoefficientRow indices coeff) (fun (g, amount) => amount * x g) =
      sumAt indices (fun g => coeff g * x g) := by
  induction indices with
  | nil => rfl
  | cons g rest ih =>
    unfold prepareCoefficientRow at ih ⊢
    by_cases empty : coeff g = 0
    · simp only [List.filterMap_cons, empty, if_true, sumAt_cons, zero_mul, zero_add]
      exact ih
    · simp only [List.filterMap_cons, if_neg empty, sumAt_cons, ih]

private def expandCoefficientRow (w : I.View) (row : List (Fin (G.count w) × R)) : Side → C w → R :=
  fun side coord => sumAt row (fun (g, amount) => amount * generatorAt decode G w g side coord)

omit [Keys I] in
private theorem expandCoefficientRow_eq (w : I.View) (coeff : Fin (G.count w) → R) :
    expandCoefficientRow decode G w (prepareCoefficientRow (List.finRange (G.count w)) coeff) =
      expand decode G w coeff := by
  funext side coord
  exact coefficientRow_sum _ coeff (fun g => generatorAt decode G w g side coord)

private def pairEq (w : I.View) (x y : Side → C w → R) : Bool :=
  (M.coordinates w).all fun coord =>
    decide (x .left coord = y .left coord) && decide (x .right coord = y .right coord)

omit [Semiring R] in
private theorem pairEq_iff {w : I.View} {x y : Side → C w → R} :
    pairEq M w x y = true ↔ x = y := by
  simp only [pairEq, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    funext side coord
    cases side
    · exact (h coord (M.complete coord)).1
    · exact (h coord (M.complete coord)).2
  · rintro rfl _ _
    exact ⟨rfl, rfl⟩

private def checkRoot (initial : Side → C v → R) : Bool :=
  let targets := M.coordinates v
  if targets.isEmpty then true else
    let coefficients := prepareCoefficientRow (List.finRange (G.count v)) (decode ∘ G.root)
    let expected := expandCoefficientRow decode G v coefficients
    targets.all fun coord =>
      decide (expected .left coord = initial .left coord) &&
        decide (expected .right coord = initial .right coord)

private theorem checkRoot_iff (initial : Side → C v → R) :
    checkRoot M decode G initial = true ↔ expand decode G v (decode ∘ G.root) = initial := by
  have comparison : checkRoot M decode G initial = pairEq M v (expand decode G v (decode ∘ G.root)) initial := by
    by_cases empty : (M.coordinates v).isEmpty = true
    · simp [checkRoot, pairEq, List.isEmpty_iff.mp empty]
    · simp [checkRoot, pairEq, empty, expandCoefficientRow_eq]
  rw [comparison, pairEq_iff]

private def checkProbeEntries (w : I.View) (generators : List (Fin (G.count w)))
    (entries : List (C w × R)) : Bool :=
  generators.all fun g => decide
    (observePrepared entries (generatorAt decode G w g .left) =
      observePrepared entries (generatorAt decode G w g .right))

private def checkProbes (w : I.View) (generators : List (Fin (G.count w))) : Bool :=
  (M.probes w).all fun wgt =>
    checkProbeEntries decode G w generators ((M.coordinates w).map fun coord => (coord, wgt coord))

private theorem checkProbes_iff (w : I.View) :
    checkProbes M decode G w (List.finRange (G.count w)) = true ↔
      ∀ g, ∀ wgt ∈ M.probes w, M.observe wgt (generatorAt decode G w g .left) =
        M.observe wgt (generatorAt decode G w g .right) := by
  simp only [checkProbes, checkProbeEntries, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq, observePrepared_eq]
  constructor
  · exact fun ok g wgt listed => ok wgt listed g
  · exact fun ok wgt listed g => ok g wgt listed

private def checkDerivatives {w : I.View} (a : I.Command w) (r : I.Response a)
    (values : Fin (G.count w) → C (I.next r) → R × R)
    (generators : List (Fin (G.count w))) : Bool :=
  if generators.isEmpty then true else
    let next := I.next r
    let targets := M.coordinates next
    if targets.isEmpty then true else
      let targetGenerators := List.finRange (G.count next)
      generators.all fun g =>
        let coefficients := prepareCoefficientRow targetGenerators (decode ∘ G.derivative a r g)
        let expected := expandCoefficientRow decode G next coefficients
        targets.all fun target =>
          let actual := values g target
          decide (actual.1 = expected .left target) && decide (actual.2 = expected .right target)

private theorem checkDerivatives_iff {w : I.View} (a : I.Command w) (r : I.Response a)
    (rows : Summary I w (I.next r)) (values : Fin (G.count w) → C (I.next r) → R × R)
    (exact : ∀ g target,
      values g target = (M.advance rows (generatorAt decode G w g) .left target,
        M.advance rows (generatorAt decode G w g) .right target))
    (generators : List (Fin (G.count w))) :
    checkDerivatives M decode G a r values generators = true ↔
      ∀ g ∈ generators, M.advance rows (generatorAt decode G w g) =
        expand decode G (I.next r) (decode ∘ G.derivative a r g) := by
  have expanded : checkDerivatives M decode G a r values generators = generators.all (fun g =>
      pairEq M (I.next r) (M.advance rows (generatorAt decode G w g))
        (expand decode G (I.next r) (decode ∘ G.derivative a r g))) := by
    by_cases empty : (M.coordinates (I.next r)).isEmpty = true
    · simp [checkDerivatives, pairEq, List.isEmpty_iff.mp empty]
    · cases generators with
      | nil => rfl
      | cons g gs => simp [checkDerivatives, empty, expandCoefficientRow_eq, pairEq, exact]
  simp only [expanded, List.all_eq_true, pairEq_iff]

end Span

variable [Keys I]

/-- Compress reached-state fees and index the historical reasons. -/
@[macro_inline] def Root.snapshot (X : Root I v) : Snapshot I v :=
  let peaks := arrivalIndex X.endpoints
  let seen := Std.HashSet.ofList X.reasons
  ⟨fun s => peaks[s]?, fun z => seen.contains z,
    (X.exposure.toList ++ X.endpoints.map Prod.snd).max?⟩

private theorem Root.snapshot_seen (X : Root I v) (z : I.Terminal) :
    X.snapshot.seen z = true ↔ z ∈ X.reasons := by
  simp only [Root.snapshot, Std.HashSet.contains_ofList, List.contains_iff_mem]

private theorem max?_bound (amounts : List Nat) (cap : Nat) :
    amounts.max?.all (fun k => decide (k ≤ cap)) = true ↔ ∀ k ∈ amounts, k ≤ cap := by
  simp only [Option.all_eq_true, decide_eq_true_eq]
  constructor
  · intro bound k mem
    obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem mem)
    exact (by simpa only [hit, Option.getD_some] using
      (List.le_max?_getD_of_mem (k := j) mem) : k ≤ j).trans (bound j hit)
  · exact fun bound k hit => bound k (List.max?_mem hit)

private theorem Root.snapshot_correct (X : Root I v) (cap : Nat) :
    X.snapshot.Correct cap (includeInitial (X.residual cap) cap) := by
  refine ⟨⟨?_, ?_⟩, X.snapshot_seen, ?_⟩
  · intro s k hit
    exact (arrivalIndex_maxima X.endpoints s).1 k hit
  · intro s k hit
    exact (arrivalIndex_maxima X.endpoints s).2 k hit
  · rw [show X.snapshot.exposure = (X.exposure.toList ++ X.endpoints.map Prod.snd).max? from rfl,
      max?_bound]
    simp only [includeInitial, Root.residual, Within, List.mem_append, Option.mem_toList, List.mem_map]
    constructor
    · intro h
      exact ⟨fun k hk => h k (.inl hk), fun s k hk => h k (.inr ⟨(s, k), hk, rfl⟩)⟩
    · rintro ⟨old, bound⟩ k (hk | ⟨⟨s, amount⟩, mem, rfl⟩)
      · exact old k hk
      · exact bound s amount mem

private def Covers (reasons : List I.Terminal) (X : Snapshot I v) : Prop :=
  ∀ z, X.seen z = true → z ∈ reasons

private theorem root_covers (T : Table p) (left right : Root I v) :
    Covers (reasonRegistry T left right) left.snapshot ∧
    Covers (reasonRegistry T left right) right.snapshot := by
  simp only [Covers, Root.snapshot_seen, reasonRegistry, List.mem_eraseDups,
    List.mem_append]
  exact ⟨fun _ h => Or.inl (Or.inl h), fun _ h => Or.inl (Or.inr h)⟩

private theorem listed_commandReason (T : Table p) (left right : Root I v)
    {w : I.View} (a : I.Command w) (s : I.State w) {z : I.Terminal}
    (h : z ∈ commandReasons T a s) : z ∈ reasonRegistry T left right := by
  simp only [reasonRegistry, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  exact .inr ⟨w, T.allViews w, s, T.allStates s, a, T.allCommands a, h⟩

private def replayStep (T : Table p) (X : Snapshot I v) (a : I.Command v)
    (r : I.Response a) : Snapshot I (I.next r) :=
  (Summary.edge T a r).apply T X

private theorem addReason_covers (T : Table p) {reasons : List I.Terminal} {X : Snapshot I v}
    {sources : I.State v → List I.Terminal} (hX : Covers reasons X)
    (listed : ∀ s z, z ∈ sources s → z ∈ reasons) (z : I.Terminal)
    (hit : addReason T X sources z = true) : z ∈ reasons := by
  simp only [addReason, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    List.contains_iff_mem] at hit
  rcases hit with prior | ⟨s, _, _, localHit⟩
  · exact hX z prior
  · exact listed s z localHit

private theorem replayStep_covers (T : Table p) {left right : Root I v} {w : I.View}
    {X : Snapshot I w} (hX : Covers (reasonRegistry T left right) X)
    (a : I.Command w) (r : I.Response a) :
    Covers (reasonRegistry T left right) (replayStep T X a r) := by
  apply addReason_covers T hX
  intro s z hit
  obtain ⟨fee, row⟩ := ((Summary.edge_correct T a r).2.2 s z).1 hit
  exact listed_commandReason T left right a s ((commandReasons_correct T a s z).2 ⟨fee, row⟩)

private abbrev Weight := Tropical (WithTop (OrderDual Int))

private def weight (x : Option Int) : Weight :=
  Tropical.trop (show WithTop (OrderDual Int) from x)

private def natWeight (x : Option Nat) : Weight := weight (x.map Int.ofNat)

private def exposureWeight (x : Option Nat) : Weight := natWeight (some (x.getD 0))

@[simp] private theorem natWeight_none : natWeight none = 0 := rfl

@[simp] private theorem natWeight_zero : natWeight (some 0) = 1 := rfl

private theorem natWeight_some_injective {x y : Nat}
    (h : natWeight (some x) = natWeight (some y)) : x = y := by
  have eq : (some (Int.ofNat x) : Option Int) = some (Int.ofNat y) :=
    Tropical.trop_injective h
  exact Int.ofNat.inj (Option.some.inj eq)

private theorem natWeight_mul (x y : Option Nat) :
    natWeight x * natWeight y = natWeight (x.bind fun a => y.map (a + ·)) := by
  cases x <;> cases y <;> rfl

private theorem natWeight_add (x y : Option Nat) :
    natWeight x + natWeight y = natWeight (x.toList ++ y.toList).max? := by
  cases x with
  | none => cases y <;> simp
  | some a =>
    cases y with
    | none => simp
    | some b =>
      apply Tropical.untrop_injective
      rw [Tropical.untrop_add]
      simp only [natWeight, weight, Option.map_some, Tropical.untrop_trop, Option.toList_some,
        List.cons_append, List.nil_append, List.max?_cons, List.max?_nil, Option.elim]
      change min (↑(OrderDual.toDual (Int.ofNat a)) : WithTop (OrderDual Int))
        (↑(OrderDual.toDual (Int.ofNat b))) = ↑(OrderDual.toDual (Int.ofNat (max a b)))
      rw [← WithTop.coe_min]
      congr 1
      change max (Int.ofNat a) (Int.ofNat b) = Int.ofNat (max a b)
      rcases le_total a b with bound | bound
      · rw [max_eq_right bound]
        exact Int.max_eq_right (Int.ofNat_le.mpr bound)
      · rw [max_eq_left bound]
        exact Int.max_eq_left (Int.ofNat_le.mpr bound)

private theorem max?_prefix (x : Option Nat) (rest : List Nat) :
    (x.toList ++ rest.max?.toList).max? = (x.toList ++ rest).max? := by
  cases x <;> cases h : rest.max? <;> simp [h, Option.elim]

private theorem weightedTotals_cons {A : Type j} (s : A) (rest : List A)
    (x y : A → Option Nat) :
    weightedTotals (s :: rest) x y =
      ((x s).bind fun a => (y s).map (a + ·)).toList ++ weightedTotals rest x y := by
  cases hx : x s <;> cases hy : y s <;> simp [weightedTotals, hx, hy]

private theorem sumAt_weighted {A : Type j} (indices : List A) (x y : A → Option Nat) :
    sumAt indices (fun s => natWeight (x s) * natWeight (y s)) =
      natWeight (weightedTotals indices x y).max? := by
  induction indices with
  | nil => rfl
  | cons s rest ih =>
    rw [sumAt_cons, ih, natWeight_mul, natWeight_add, max?_prefix, weightedTotals_cons]

private theorem exposureWeight_add (x y : Option Nat) :
    exposureWeight (x.toList ++ y.toList).max? = exposureWeight x + natWeight y := by
  cases x with
  | none =>
    cases y with
    | none => simp [exposureWeight]
    | some k =>
      change natWeight (some k) = natWeight (some 0) + natWeight (some k)
      rw [natWeight_add]
      simp
  | some k => cases y <;> simp [exposureWeight, natWeight_add]

private theorem exposureWithin_of_eq {x y : Option Nat} (cap : Nat)
    (h : exposureWeight x = exposureWeight y) :
    x.all (fun k => decide (k ≤ cap)) = true ↔ y.all (fun k => decide (k ≤ cap)) = true := by
  have eq : x.getD 0 = y.getD 0 := natWeight_some_injective h
  cases x <;> cases y <;> cases eq <;> simp

-- The two truth values form the semiring with disjunction and conjunction.
-- Mathlib's optional one-element tropical carrier supplies its algebraic laws.
private abbrev TruthValue := Tropical (WithTop PUnit.{1})

private def truth (b : Bool) : TruthValue := if b then 1 else 0

@[simp] private theorem truth_false : truth false = 0 := rfl

@[simp] private theorem truth_true : truth true = 1 := rfl

private theorem truth_injective : Function.Injective truth := by
  intro x y h
  have different : truth false ≠ truth true := by decide
  cases x <;> cases y
  · rfl
  · exact (different h).elim
  · exact (different h.symm).elim
  · rfl

private theorem truth_or (a b : Bool) : truth a + truth b = truth (a || b) := by
  cases a <;> cases b <;> decide

private theorem truth_and (a b : Bool) : truth a * truth b = truth (a && b) := by
  cases a <;> cases b <;> decide

private theorem sumAt_truth {A : Type j} (indices : List A) (f : A → Bool) :
    sumAt indices (fun s => truth (f s)) = truth (indices.any f) := by
  induction indices with
  | nil => rfl
  | cons s rest ih => simp only [sumAt_cons, ih, truth_or, List.any_cons]

private def numericState (X : Snapshot I v) : NumericCoordinate I v → Weight
  | none => exposureWeight X.exposure
  | some s => natWeight (X.peaks s)

private def currentCap : NumericCoordinate I v → Weight
  | none => 1
  | some _ => 0

private def exposureForm (fees : I.State v → Option Nat) : NumericCoordinate I v → Weight
  | none => 1
  | some s => natWeight (fees s)

private def numericModel (T : Table p) : LinearModel I (NumericCoordinate I) Weight where
  coordinates w := none :: (T.states w).map some
  complete := by
    intro w coord
    cases coord with
    | none => exact List.mem_cons_self
    | some s => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := some) (T.allStates s))
  matrix rows source target := match target with
    | none => exposureForm rows.exposed source
    | some t => match source with
      | none => 0
      | some s => natWeight (rows.returns s t)
  probes w := currentCap :: (T.commands w).map (fun a => exposureForm (commandExposure T a))

private theorem observe_currentCap (T : Table p) (x : NumericCoordinate I v → Weight) :
    (numericModel T).observe currentCap x = x none := by
  change x none * 1 + sumAt ((T.states v).map some) (fun s => x s * currentCap s) = _
  rw [sumAt_map]
  simp [sumAt, currentCap]

private theorem numeric_currentCap (T : Table p) (X : Snapshot I v) :
    (numericModel T).observe currentCap (numericState X) = exposureWeight X.exposure :=
  observe_currentCap T (numericState X)

private theorem numeric_exposure (T : Table p) (X : Snapshot I v)
    (fees : I.State v → Option Nat) :
    (numericModel T).observe (exposureForm fees) (numericState X) =
      exposureWeight (addExposure T X fees) := by
  change exposureWeight X.exposure * 1 +
    sumAt ((T.states v).map some) (fun s => numericState X s * exposureForm fees s) = _
  rw [mul_one, sumAt_map]
  change exposureWeight X.exposure +
    sumAt (T.states v) (fun s => natWeight (X.peaks s) * natWeight (fees s)) = _
  rw [sumAt_weighted]
  exact (exposureWeight_add _ _).symm

private theorem numeric_replayStep (T : Table p) (X : Side → Snapshot I v) (a : I.Command v)
    (r : I.Response a) :
    (numericModel T).advance (Summary.edge T a r) (numericState ∘ X) =
      fun side => numericState (replayStep T (X side) a r) := by
  funext side target
  cases target with
  | none => exact numeric_exposure T (X side) (Summary.edge T a r).exposed
  | some t =>
    let A := Summary.edge T a r
    change exposureWeight (X side).exposure * 0 +
      sumAt ((T.states v).map some)
        (fun source => numericState (X side) source * (numericModel T).matrix A source (some t)) =
      natWeight (A.advance T (X side).peaks t)
    rw [mul_zero, zero_add, sumAt_map, Summary.advance_eq]
    exact sumAt_weighted (T.states v) (X side).peaks (fun s => A.returns s t)

private def booleanCoordinates (T : Table p) (reasons : List I.Terminal) (w : I.View) :
    List (BooleanCoordinate I reasons w) :=
  (T.states w).map Sum.inl ++ reasons.attach.map Sum.inr

private def booleanState {reasons : List I.Terminal} (X : Snapshot I v) :
    BooleanCoordinate I reasons v → Bool
  | .inl s => (X.peaks s).isSome
  | .inr z => X.seen z.val

private def liveMask {reasons : List I.Terminal} : BooleanCoordinate I reasons v → Bool
  | .inl _ => true
  | .inr _ => false

private def currentReason {reasons : List I.Terminal} (z : ReasonKey I reasons) :
    BooleanCoordinate I reasons v → Bool
  | .inl _ => false
  | .inr u => decide (u.val = z.val)

private def reasonForm {reasons : List I.Terminal} (sources : I.State v → List I.Terminal)
    (z : ReasonKey I reasons) : BooleanCoordinate I reasons v → Bool
  | .inl s => (sources s).contains z.val
  | .inr u => decide (u.val = z.val)

private def booleanModel (T : Table p) (reasons : List I.Terminal) :
    LinearModel I (BooleanCoordinate I reasons) TruthValue where
  coordinates := booleanCoordinates T reasons
  complete := by
    intro w coord
    cases coord with
    | inl s => exact List.mem_append_left _ (List.mem_map_of_mem (f := Sum.inl) (T.allStates s))
    | inr z => exact List.mem_append_right _ (List.mem_map_of_mem (f := Sum.inr) (List.mem_attach ..))
  matrix rows source target := truth (match target with
    | .inr z => reasonForm rows.reasons z source
    | .inl t => match source with
      | .inl s => (rows.returns s t).isSome
      | .inr _ => false)
  probes w :=
    (truth ∘ liveMask) ::
      (reasons.attach.map fun z => truth ∘ currentReason z) ++
      (T.commands w).flatMap (fun a => reasons.attach.map fun z => truth ∘ reasonForm (commandReasons T a) z)

private theorem boolean_observe (T : Table p) {reasons : List I.Terminal}
    (x mask : BooleanCoordinate I reasons v → Bool) :
    (booleanModel T reasons).observe (truth ∘ mask) (truth ∘ x) =
      truth (((T.states v).any fun s => x (.inl s) && mask (.inl s)) ||
        (reasons.attach.any fun z => x (.inr z) && mask (.inr z))) := by
  change sumAt (booleanCoordinates T reasons v) (fun k => truth (x k) * truth (mask k)) = _
  simp only [truth_and, sumAt_truth, booleanCoordinates, List.any_append, List.any_map]
  rfl

private theorem any_historical {reasons : List I.Terminal} (x : ReasonKey I reasons → Bool)
    (z : ReasonKey I reasons) :
    (reasons.attach.any fun u => x u && decide (u.val = z.val)) = x z := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_attach, true_and]
  exact ⟨fun ⟨u, seen, same⟩ => (Subtype.ext same : u = z) ▸ seen, fun seen => ⟨z, seen, rfl⟩⟩

private theorem any_false {A : Type j} (indices : List A) :
    (indices.any fun _ => false) = false :=
  List.any_eq_false.2 (by simp)

private theorem observe_live (T : Table p) {reasons : List I.Terminal}
    (x : BooleanCoordinate I reasons v → Bool) :
    (booleanModel T reasons).observe (truth ∘ liveMask) (truth ∘ x) =
      truth ((T.states v).any fun s => x (.inl s)) := by
  rw [boolean_observe]
  simp only [liveMask, Bool.and_true, Bool.and_false, any_false, Bool.or_false]

private theorem observe_currentReason (T : Table p) {reasons : List I.Terminal}
    (x : BooleanCoordinate I reasons v → Bool) (z : ReasonKey I reasons) :
    (booleanModel T reasons).observe (truth ∘ currentReason z) (truth ∘ x) = truth (x (.inr z)) := by
  rw [boolean_observe]
  simp only [currentReason, Bool.and_false, any_false, Bool.false_or]
  rw [any_historical (fun u => x (.inr u)) z]

private theorem boolean_live (T : Table p) {reasons : List I.Terminal} (X : Snapshot I v) :
    (booleanModel T reasons).observe (truth ∘ liveMask) (truth ∘ booleanState X) =
      truth ((T.states v).any (fun s => (X.peaks s).isSome)) :=
  observe_live T (booleanState X)

private theorem boolean_currentReason (T : Table p) {reasons : List I.Terminal}
    (X : Snapshot I v) (z : ReasonKey I reasons) :
    (booleanModel T reasons).observe (truth ∘ currentReason z) (truth ∘ booleanState X) =
      truth (X.seen z.val) :=
  observe_currentReason T (booleanState X) z

private theorem boolean_reason (T : Table p) {reasons : List I.Terminal}
    (X : Snapshot I v) (sources : I.State v → List I.Terminal) (z : ReasonKey I reasons) :
    (booleanModel T reasons).observe (truth ∘ reasonForm sources z) (truth ∘ booleanState X) =
      truth (addReason T X sources z.val) := by
  rw [boolean_observe]
  simp only [reasonForm, booleanState, addReason, Bool.or_comm]
  rw [any_historical (fun u => X.seen u.val) z]

private def checkBooleanProbe {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (generators : List (Fin (G.count w))) (observe : (BooleanCoordinate I reasons w → Bool) → Bool) : Bool :=
  generators.all fun g => observe (G.generator w g .left) == observe (G.generator w g .right)

private theorem checkBooleanProbe_eq (T : Table p) {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (generators : List (Fin (G.count w))) (mask : BooleanCoordinate I reasons w → Bool)
    (observe : (BooleanCoordinate I reasons w → Bool) → Bool)
    (exact : ∀ x, (booleanModel T reasons).observe (truth ∘ mask) (truth ∘ x) = truth (observe x)) :
    checkBooleanProbe G w generators observe =
      checkProbeEntries truth G w generators
        (((booleanModel T reasons).coordinates w).map fun coord => (coord, truth (mask coord))) := by
  unfold checkBooleanProbe checkProbeEntries
  apply congrArg generators.all
  funext g
  rw [observePrepared_eq (booleanModel T reasons), observePrepared_eq (booleanModel T reasons)]
  change _ = decide ((booleanModel T reasons).observe (truth ∘ mask) (truth ∘ G.generator w g .left) =
    (booleanModel T reasons).observe (truth ∘ mask) (truth ∘ G.generator w g .right))
  rw [exact, exact]
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq, decide_eq_true_eq, truth_injective.eq_iff]

private def checkCurrentBooleanProbes (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (generators : List (Fin (G.count w))) : Bool :=
  if generators.isEmpty then true else
    let states := T.states w
    checkBooleanProbe G w generators (fun x => states.any fun s => x (.inl s)) &&
      reasons.attach.all fun z => checkBooleanProbe G w generators (fun x => x (.inr z))

private theorem checkCurrentBooleanProbes_eq (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (generators : List (Fin (G.count w))) :
    checkCurrentBooleanProbes T reasons G w generators =
      ((truth ∘ liveMask) :: reasons.attach.map (fun z => truth ∘ currentReason z)).all
        (fun mask => checkProbeEntries truth G w generators
          (((booleanModel T reasons).coordinates w).map fun coord => (coord, mask coord))) := by
  cases generators with
  | nil => simp [checkCurrentBooleanProbes, checkProbeEntries]
  | cons g gs =>
    simp only [checkCurrentBooleanProbes, List.isEmpty_cons, Bool.false_eq_true, if_false,
      List.all_cons, List.all_map, Function.comp_apply]
    rw [checkBooleanProbe_eq T G w (g :: gs) liveMask _ (observe_live T)]
    congr 1
    apply congrArg reasons.attach.all
    funext z
    exact checkBooleanProbe_eq T G w (g :: gs) (currentReason z) _ (fun x => observe_currentReason T x z)

private theorem support_weighted {A : Type j} (indices : List A) (x y : A → Option Nat) :
    (weightedTotals indices x y).max?.isSome =
      indices.any (fun s => (x s).isSome && (y s).isSome) := by
  induction indices with
  | nil => rfl
  | cons s rest ih =>
    rw [weightedTotals_cons, List.any_cons, ← ih]
    cases x s <;> cases y s <;> simp [Option.bind, Option.toList]

private theorem boolean_replayStep (T : Table p) {reasons : List I.Terminal}
    (X : Side → Snapshot I v) (a : I.Command v) (r : I.Response a) :
    (booleanModel T reasons).advance (Summary.edge T a r) (fun side => truth ∘ booleanState (X side)) =
      fun side => truth ∘ booleanState (replayStep T (X side) a r) := by
  funext side target
  cases target with
  | inr z => exact boolean_reason T (X side) (Summary.edge T a r).reasons z
  | inl t =>
    let A := Summary.edge T a r
    let mask : BooleanCoordinate I reasons v → Bool := fun
      | .inl s => (A.returns s t).isSome
      | .inr _ => false
    have same : (fun source => (booleanModel T reasons).matrix A source (.inl t)) =
        truth ∘ mask := by
      funext source
      cases source <;> rfl
    unfold LinearModel.advance
    rw [same]
    change (booleanModel T reasons).observe (truth ∘ mask) (truth ∘ booleanState (X side)) =
      truth (A.advance T (X side).peaks t).isSome
    rw [boolean_observe, Summary.advance_eq, support_weighted]
    simp only [mask, booleanState, Bool.and_false, any_false, Bool.or_false]

-- Index the sparse columns by target.  Exposure and reason columns are
-- independent of the selected reply and are prepared before the reply loop.
private def columnAt {A : Type i} {B : Type j} [DecidableEq A] [Hashable A]
    (index : Std.HashMap A (List (A × B))) (target : A) : List B :=
  (index.getD target []).map Prod.snd

private theorem mem_columnAt {A : Type i} {B : Type j} [DecidableEq A] [Hashable A]
    (rows : List (A × B)) (target : A) (value : B) :
    value ∈ columnAt (indexBy rows Prod.fst) target ↔ (target, value) ∈ rows := by
  simp only [columnAt, List.mem_map, mem_indexBy_iff]
  constructor
  · rintro ⟨⟨t, x⟩, ⟨hit, tEq⟩, xEq⟩
    change t = target at tEq
    change x = value at xEq
    subst t; subst x
    exact hit
  · intro hit
    exact ⟨(target, value), ⟨hit, rfl⟩, rfl⟩

private abbrev ReturnColumns (I : Interface.{i}) [Keys I] (w u : I.View) :=
  Std.HashMap (I.State u) (List (I.State u × (I.State w × Nat)))

private abbrev StopColumns (I : Interface.{i}) [Keys I] (w : I.View) :=
  Std.HashMap I.Terminal (List (I.Terminal × I.State w))

private def returningByTarget {a : I.Command v} [Hashable (I.Response a)]
    (batch : CommandBatch a) (r : I.Response a) : ReturnColumns I v (I.next r) :=
  indexBy ((batch.reply r).map fun (s, t, fee) => (t, (s, fee))) Prod.fst

private def stoppedByReason {a : I.Command v} [Hashable (I.Response a)]
    (batch : CommandBatch a) : StopColumns I v :=
  indexBy (batch.stopped.map Prod.swap) Prod.fst

private theorem mem_returningByTarget (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (r : I.Response a) (s : I.State v) (t : I.State (I.next r)) (fee : Nat) :
    (s, fee) ∈ columnAt (returningByTarget (CommandBatch.prepare T a) r) t ↔
      (Summary.edge T a r).returns s t = some fee := by
  rw [returningByTarget, mem_columnAt, ← CommandBatch.mem_reply]
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨u, x, k⟩, listed, equal⟩
    obtain ⟨rfl, rest⟩ := Prod.mk.inj equal
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj rest
    exact listed
  · intro hit
    exact ⟨(s, t, fee), hit, rfl⟩

private theorem mem_stoppedByReason (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (s : I.State v) (z : I.Terminal) :
    s ∈ columnAt (stoppedByReason (CommandBatch.prepare T a)) z ↔ z ∈ commandReasons T a s := by
  rw [stoppedByReason, mem_columnAt, ← CommandBatch.mem_stopped]
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨u, x⟩, listed, equal⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    exact listed
  · intro hit
    exact ⟨(s, z), hit, rfl⟩

private theorem indexBy_key {A : Type i} {B : Type j} [DecidableEq B] [Hashable B]
    (rows : List A) (key : A → B) (b : B) (present : b ∈ indexBy rows key) :
    ∃ x ∈ rows, key x = b := by
  induction rows with
  | nil => simp [indexBy] at present
  | cons x rest ih =>
    by_cases same : key x = b
    · exact ⟨x, List.mem_cons_self, same⟩
    · change b ∈ (indexBy rest key).alter (key x) (fun found => some (x :: found.getD [])) at present
      rw [Std.HashMap.mem_alter_of_beq_eq_false (beq_eq_false_iff_ne.2 same)] at present
      obtain ⟨y, actual, equal⟩ := ih present
      exact ⟨y, List.mem_cons_of_mem _ actual, equal⟩

private theorem stoppedByReason_registered (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    {reasons : List I.Terminal} (registered : ∀ s z, z ∈ commandReasons T a s → z ∈ reasons)
    (z : I.Terminal) (present : z ∈ stoppedByReason (CommandBatch.prepare T a)) : z ∈ reasons := by
  obtain ⟨entry, hit, equal⟩ := indexBy_key _ _ z present
  obtain ⟨⟨s, label⟩, actual, rfl⟩ := List.mem_map.1 hit
  change label = z at equal
  subst label
  exact registered s z ((CommandBatch.mem_stopped T a s z).1 actual)

private theorem stoppedByReason_inRegistry (T : Table p) (left right : Root I v)
    {w : I.View} (a : I.Command w) [Hashable (I.Response a)] (z : I.Terminal) :
    z ∈ stoppedByReason (CommandBatch.prepare T a) → z ∈ reasonRegistry T left right :=
  stoppedByReason_registered T a (fun s _ hit => listed_commandReason T left right a s hit) z

private theorem noStoppedSources {w : I.View} (stopped : StopColumns I w)
    (z : I.Terminal) (absent : z ∉ stopped) : columnAt stopped z = [] := by
  simp only [columnAt, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_eq_none absent,
    Option.getD_none, List.map_nil]

private def reasonObservation {reasons : List I.Terminal} (sources : List (I.State v))
    (z : ReasonKey I reasons) (x : BooleanCoordinate I reasons v → Bool) : Bool :=
  x (.inr z) || (sources.any fun s => x (.inl s))

private theorem observe_commandReason (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    {reasons : List I.Terminal} (z : ReasonKey I reasons) (x : BooleanCoordinate I reasons v → Bool) :
    (booleanModel T reasons).observe (truth ∘ reasonForm (commandReasons T a) z) (truth ∘ x) =
      truth (reasonObservation (columnAt (stoppedByReason (CommandBatch.prepare T a)) z.val) z x) := by
  rw [boolean_observe]
  simp only [reasonForm, reasonObservation]
  rw [any_historical (fun u => x (.inr u)) z]
  rw [Bool.or_comm (x (.inr z))]
  apply congrArg truth
  apply congrArg (· || x (.inr z))
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, mem_stoppedByReason]
  exact ⟨fun ⟨s, _, live, emits⟩ => ⟨s, emits, live⟩,
    fun ⟨s, emits, live⟩ => ⟨s, T.allStates s, live, emits⟩⟩

private abbrev ReasonValues (I : Interface.{i}) [Keys I] (n : Nat) :=
  Std.HashMap I.Terminal (Vector (Bool × Bool) n)

private def reasonValuesRow {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (z : ReasonKey I reasons) (sources : List (I.State w)) : Vector (Bool × Bool) (G.count w) :=
  Vector.ofFn fun g =>
    (reasonObservation sources z (G.generator w g .left), reasonObservation sources z (G.generator w g .right))

private def reasonValueEntries {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (stopped : StopColumns I w) (registered : ∀ z, z ∈ stopped → z ∈ reasons) :
    List (I.Terminal × Vector (Bool × Bool) (G.count w)) :=
  stopped.toList.pmap
    (fun entry listed => (entry.1, reasonValuesRow G w ⟨entry.1, listed⟩ (entry.2.map Prod.snd)))
    (fun entry hit => registered entry.1 (Std.HashMap.mem_iff_isSome_getElem?.2
      (Option.isSome_of_eq_some (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 hit))))

-- Compute vectors only for actual stopped buckets. Historical-only labels
-- keep their generator bits without a cache entry.
private def prepareReasonValues {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (stopped : StopColumns I w) (registered : ∀ z, z ∈ stopped → z ∈ reasons) : ReasonValues I (G.count w) :=
  Std.HashMap.ofList (reasonValueEntries G w stopped registered)

private theorem reasonValueEntries_keys {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (stopped : StopColumns I w) (registered : ∀ z, z ∈ stopped → z ∈ reasons) :
    (reasonValueEntries G w stopped registered).map Prod.fst = stopped.keys := by
  simp only [reasonValueEntries, List.map_pmap, List.pmap_eq_map, Std.HashMap.map_fst_toList_eq_keys]

private theorem prepareReasonValues_mem {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (stopped : StopColumns I w) (registered : ∀ z, z ∈ stopped → z ∈ reasons) (z : I.Terminal) :
    z ∈ prepareReasonValues G w stopped registered ↔ z ∈ stopped := by
  rw [prepareReasonValues, Std.HashMap.mem_ofList, reasonValueEntries_keys,
    List.contains_iff_mem, Std.HashMap.mem_keys]

private theorem prepareReasonValues_get {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (stopped : StopColumns I w) (registered : ∀ z, z ∈ stopped → z ∈ reasons) (z : ReasonKey I reasons) :
    (prepareReasonValues G w stopped registered)[z.val]? =
      stopped[z.val]?.map (fun bucket => reasonValuesRow G w z (bucket.map Prod.snd)) := by
  cases lookup : stopped[z.val]? with
  | none =>
    apply Std.HashMap.getElem?_eq_none
    rw [prepareReasonValues_mem, Std.HashMap.mem_iff_isSome_getElem?, lookup]
    simp
  | some bucket =>
    simp only [prepareReasonValues, Option.map_some]
    apply Std.HashMap.getElem?_ofList_of_mem (k := z.val) (by simp)
    · exact (Std.HashMap.distinct_keys_toList (m := stopped)).pmap _ (by intros; assumption)
    · have present : (z.val, bucket) ∈ stopped.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 lookup
      exact List.mem_pmap_of_mem present

private def checkReasonRow {n : Nat} (generators : List (Fin n)) (row : Vector (Bool × Bool) n) : Bool :=
  generators.all fun g =>
    let result := row[g.val]
    result.1 == result.2

private def checkFinalBooleanProbes {n : Nat} (generators : List (Fin n)) (values : ReasonValues I n) : Bool :=
  values.all fun _ => checkReasonRow generators

private theorem checkReasonRow_eq (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) {w : I.View}
    (generators : List (Fin (G.count w))) (a : I.Command w) [Hashable (I.Response a)]
    (z : ReasonKey I reasons) (bucket : List (I.Terminal × I.State w))
    (lookup : (stoppedByReason (CommandBatch.prepare T a))[z.val]? = some bucket) :
    checkReasonRow generators (reasonValuesRow G w z (bucket.map Prod.snd)) =
      checkProbeEntries truth G w generators (((booleanModel T reasons).coordinates w).map
        fun coord => (coord, truth (reasonForm (commandReasons T a) z coord))) := by
  rw [← checkBooleanProbe_eq T G w generators (reasonForm (commandReasons T a) z) _
    (observe_commandReason T a z)]
  simp only [checkReasonRow, reasonValuesRow, checkBooleanProbe, Vector.getElem_ofFn,
    columnAt, Std.HashMap.getD_eq_getD_getElem?, lookup, Option.getD_some]

private theorem checkFinalBooleanProbes_iff (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) {w : I.View}
    (generators : List (Fin (G.count w))) (a : I.Command w) [Hashable (I.Response a)]
    (registered : ∀ z, z ∈ stoppedByReason (CommandBatch.prepare T a) → z ∈ reasons) :
    checkFinalBooleanProbes generators
      (prepareReasonValues G w (stoppedByReason (CommandBatch.prepare T a)) registered) = true ↔
    ∀ z : ReasonKey I reasons, z.val ∈ stoppedByReason (CommandBatch.prepare T a) →
      checkProbeEntries truth G w generators (((booleanModel T reasons).coordinates w).map
        fun coord => (coord, truth (reasonForm (commandReasons T a) z coord))) = true := by
  unfold checkFinalBooleanProbes
  rw [← Std.HashMap.all_toList, List.all_eq_true]
  constructor
  · intro valid z emitted
    obtain ⟨bucket, lookup⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 emitted)
    have present : (z.val, reasonValuesRow G w z (bucket.map Prod.snd)) ∈
        (prepareReasonValues G w (stoppedByReason (CommandBatch.prepare T a)) registered).toList := by
      apply Std.HashMap.mem_toList_iff_getElem?_eq_some.2
      rw [prepareReasonValues_get, lookup]
      rfl
    rw [← checkReasonRow_eq T reasons G generators a z bucket lookup]
    exact valid _ present
  · rintro valid ⟨label, row⟩ present
    have cached := Std.HashMap.mem_toList_iff_getElem?_eq_some.1 present
    have emitted := (prepareReasonValues_mem G w _ registered label).1
      (Std.HashMap.mem_iff_isSome_getElem?.2 (Option.isSome_of_eq_some cached))
    let z : ReasonKey I reasons := ⟨label, registered label emitted⟩
    obtain ⟨bucket, lookup⟩ := Option.isSome_iff_exists.1 (Std.HashMap.mem_iff_isSome_getElem?.1 emitted)
    have exactRow := prepareReasonValues_get G w _ registered z
    change (prepareReasonValues G w _ registered)[z.val]? = some row at cached
    change (stoppedByReason (CommandBatch.prepare T a))[z.val]? = some bucket at lookup
    rw [cached, lookup] at exactRow
    have same := Option.some.inj exactRow
    change checkReasonRow generators row = true
    rw [same, checkReasonRow_eq T reasons G generators a z bucket lookup]
    exact valid z emitted

private theorem checkHistoryOnlyFinal_eq (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) {w : I.View}
    (generators : List (Fin (G.count w))) (a : I.Command w) [Hashable (I.Response a)]
    (z : ReasonKey I reasons) (absent : z.val ∉ stoppedByReason (CommandBatch.prepare T a)) :
    checkProbeEntries truth G w generators (((booleanModel T reasons).coordinates w).map
        fun coord => (coord, truth (reasonForm (commandReasons T a) z coord))) =
      checkProbeEntries truth G w generators (((booleanModel T reasons).coordinates w).map
        fun coord => (coord, truth (currentReason z coord))) := by
  rw [← checkBooleanProbe_eq T G w generators (reasonForm (commandReasons T a) z) _
      (observe_commandReason T a z),
    ← checkBooleanProbe_eq T G w generators (currentReason z) _ (fun x => observe_currentReason T x z)]
  rw [noStoppedSources _ _ absent]
  apply congrArg (checkBooleanProbe G w generators)
  funext x
  simp only [reasonObservation, List.any_nil, Bool.or_false]

private theorem checkBooleanProbes_eq (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (generators : List (Fin (G.count w))) [∀ {w} (a : I.Command w), Hashable (I.Response a)]
    (registered : ∀ (a : I.Command w) z, z ∈ stoppedByReason (CommandBatch.prepare T a) → z ∈ reasons) :
    (checkCurrentBooleanProbes T reasons G w generators &&
      (T.commands w).all fun a => checkFinalBooleanProbes generators
        (prepareReasonValues G w (stoppedByReason (CommandBatch.prepare T a)) (registered a))) =
      checkProbes (booleanModel T reasons) truth G w generators := by
  unfold checkProbes
  change _ = ((truth ∘ liveMask) :: (reasons.attach.map fun z => truth ∘ currentReason z) ++
      (T.commands w).flatMap (fun a => reasons.attach.map fun z => truth ∘ reasonForm (commandReasons T a) z)).all
    (fun mask => checkProbeEntries truth G w generators
      (((booleanModel T reasons).coordinates w).map fun coord => (coord, mask coord)))
  apply Bool.eq_iff_iff.2
  simp only [checkCurrentBooleanProbes_eq, List.all_cons, List.all_append, List.all_map, List.all_flatMap,
    Function.comp_def, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, checkFinalBooleanProbes_iff]
  constructor
  · rintro ⟨⟨live, current⟩, final⟩
    refine ⟨⟨live, current⟩, fun a listed z => ?_⟩
    by_cases emits : z.val ∈ stoppedByReason (CommandBatch.prepare T a)
    · exact final a listed z emits
    · rw [checkHistoryOnlyFinal_eq T reasons G generators a z emits]
      exact current z
  · rintro ⟨⟨live, current⟩, final⟩
    exact ⟨⟨live, current⟩, fun a listed z _ => final a listed z⟩

private theorem mem_liftEntries {A B : Type i} {C : Type} (f : A → B) (inj : Function.Injective f)
    (xs : List (A × C)) (a : A) (c : C) :
    (f a, c) ∈ xs.map (fun (s, k) => (f s, k)) ↔ (a, c) ∈ xs := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨⟨s, k⟩, hit, equal⟩
    obtain ⟨hs, rfl⟩ := Prod.mk.inj equal
    obtain rfl := inj hs
    exact hit
  · intro hit
    exact ⟨(a, c), hit, rfl⟩

private def exposureFees (entries : List (I.State v × Nat)) : List (NumericCoordinate I v × Nat) :=
  (none, 0) :: entries.map fun (s, k) => (some s, k)

private def numericReturnFees {u : I.View} (incoming : ReturnColumns I v u) (t : I.State u) :
    List (NumericCoordinate I v × Nat) :=
  (columnAt incoming t).map fun (s, k) => (some s, k)

private def pricedEntries (entries : List (NumericCoordinate I v × Nat)) :
    List (NumericCoordinate I v × Weight) :=
  entries.map fun (s, k) => (s, natWeight (some k))

private def observeReturn {u : I.View} (entries : List (I.State u × (I.State v × Nat)))
    (x : NumericCoordinate I v → Weight) : Weight :=
  sumAt entries fun (_, s, fee) => x (some s) * natWeight (some fee)

private theorem observeReturn_eq {u : I.View} (incoming : ReturnColumns I v u) (t : I.State u)
    (x : NumericCoordinate I v → Weight) :
    observeReturn (incoming.getD t []) x = observePrepared (pricedEntries (numericReturnFees incoming t)) x := by
  simp [observeReturn, observePrepared, pricedEntries, numericReturnFees, columnAt, sumAt_map,
    Function.comp_def]

omit [Keys I] in
private theorem pricedEntries_exact (entries : List (NumericCoordinate I v × Nat))
    (source : NumericCoordinate I v) (fee : Option Nat)
    (exact : ∀ k, (source, k) ∈ entries ↔ fee = some k)
    (c : Weight) (nonzero : c ≠ 0) :
    (source, c) ∈ pricedEntries entries ↔ natWeight fee = c := by
  simp only [pricedEntries, List.mem_map]
  constructor
  · rintro ⟨⟨s, k⟩, hit, equal⟩
    obtain ⟨same, weightEq⟩ := Prod.mk.inj equal
    change s = source at same
    subst s
    exact (congrArg natWeight ((exact k).1 hit)).trans weightEq
  · intro equal
    cases hit : fee with
    | none =>
      rw [hit, natWeight_none] at equal
      exact (nonzero equal.symm).elim
    | some k =>
      rw [hit] at equal
      exact ⟨(source, k), (exact k).2 hit, congrArg (fun x => (source, x)) equal⟩

private theorem numericReturnEntries_exact (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (r : I.Response a) (t : I.State (I.next r)) (source : NumericCoordinate I v)
    (c : Weight) (nonzero : c ≠ 0) :
    (source, c) ∈ pricedEntries (numericReturnFees (returningByTarget (CommandBatch.prepare T a) r) t) ↔
      (numericModel T).matrix (Summary.edge T a r) source (some t) = c := by
  let fee := source.bind fun s => (Summary.edge T a r).returns s t
  have matrix : (numericModel T).matrix (Summary.edge T a r) source (some t) = natWeight fee := by
    cases source <;> rfl
  rw [matrix]
  apply pricedEntries_exact _ _ _ _ c nonzero
  intro k
  cases source with
  | none => simp [numericReturnFees, fee, List.mem_map]
  | some s =>
    simp only [numericReturnFees, fee, Option.bind_some]
    rw [mem_liftEntries some (fun _ _ e => Option.some.inj e), mem_returningByTarget]

private theorem tropical_idempotent {A : Type} [LinearOrder A] (x : Tropical A) : x + x = x := by
  rw [Tropical.trop_add_def, min_self]
  exact rfl

private theorem observe_returnFees (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (r : I.Response a) (t : I.State (I.next r)) (x : NumericCoordinate I v → Weight) :
    observePrepared (pricedEntries (numericReturnFees (returningByTarget (CommandBatch.prepare T a) r) t)) x =
      (numericModel T).observe (fun s => (numericModel T).matrix (Summary.edge T a r) s (some t)) x :=
  observeSparse_eq (numericModel T) tropical_idempotent _ _ x (numericReturnEntries_exact T a r t)

private theorem exposureEntries_exact (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (source : NumericCoordinate I v) (c : Weight) (nonzero : c ≠ 0) :
    (source, c) ∈ pricedEntries (exposureFees (CommandBatch.prepare T a).exposed) ↔
      exposureForm (commandExposure T a) source = c := by
  cases source with
  | none =>
    change _ ↔ natWeight (some 0) = c
    apply pricedEntries_exact _ _ _ _ c nonzero
    intro k
    simp [exposureFees, List.mem_map]
    exact eq_comm
  | some s =>
    change _ ↔ natWeight (commandExposure T a s) = c
    apply pricedEntries_exact _ _ _ _ c nonzero
    intro k
    simp only [exposureFees, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or]
    rw [mem_liftEntries some (fun _ _ e => Option.some.inj e), CommandBatch.mem_exposed]

-- The previous exposure coordinate is the first entry, including when all
-- actual rows are terminal or the generator has empty live support.
private def prepareExposureValues (G : SpanData I (NumericCoordinate I) (Option Int) v)
    (w : I.View) (exposed : List (I.State w × Nat)) : Vector (Weight × Weight) (G.count w) :=
  let entries := pricedEntries (exposureFees exposed)
  Vector.ofFn fun g => observePair entries (generatorAt weight G w g)

private theorem prepareExposureValues_get (T : Table p) (G : SpanData I (NumericCoordinate I) (Option Int) v)
    {w : I.View} (a : I.Command w) [Hashable (I.Response a)] (g : Fin (G.count w)) :
    (prepareExposureValues G w (CommandBatch.prepare T a).exposed)[g.val] =
      ((numericModel T).observe (exposureForm (commandExposure T a)) (generatorAt weight G w g .left),
        (numericModel T).observe (exposureForm (commandExposure T a)) (generatorAt weight G w g .right)) := by
  simp only [prepareExposureValues, Vector.getElem_ofFn, observePair]
  exact Prod.ext
    (observeSparse_eq (numericModel T) tropical_idempotent _ _ _ (exposureEntries_exact T a))
    (observeSparse_eq (numericModel T) tropical_idempotent _ _ _ (exposureEntries_exact T a))

private def checkCurrentNumericProbes (G : SpanData I (NumericCoordinate I) (Option Int) v)
    (w : I.View) (generators : List (Fin (G.count w))) : Bool :=
  generators.all fun g => decide (generatorAt weight G w g .left none = generatorAt weight G w g .right none)

private theorem checkCurrentNumericProbes_eq (T : Table p)
    (G : SpanData I (NumericCoordinate I) (Option Int) v) (w : I.View)
    (generators : List (Fin (G.count w))) :
    checkCurrentNumericProbes G w generators = checkProbeEntries weight G w generators
      (((numericModel T).coordinates w).map fun coord => (coord, currentCap coord)) := by
  simp only [checkCurrentNumericProbes, checkProbeEntries, observePrepared_eq (numericModel T), observe_currentCap]

private def checkFinalNumericProbes {n : Nat} (generators : List (Fin n))
    (exposure : Vector (Weight × Weight) n) : Bool :=
  generators.all fun g =>
    let result := exposure[g.val]
    decide (result.1 = result.2)

private theorem checkFinalNumericProbes_eq (T : Table p)
    (G : SpanData I (NumericCoordinate I) (Option Int) v) {w : I.View}
    (generators : List (Fin (G.count w))) (a : I.Command w) [Hashable (I.Response a)] :
    checkFinalNumericProbes generators (prepareExposureValues G w (CommandBatch.prepare T a).exposed) =
      checkProbeEntries weight G w generators
        (((numericModel T).coordinates w).map fun coord => (coord, exposureForm (commandExposure T a) coord)) := by
  simp only [checkFinalNumericProbes, checkProbeEntries, observePrepared_eq (numericModel T), prepareExposureValues_get]

private theorem checkNumericProbes_eq (T : Table p)
    (G : SpanData I (NumericCoordinate I) (Option Int) v) (w : I.View)
    (generators : List (Fin (G.count w))) [∀ {w} (a : I.Command w), Hashable (I.Response a)] :
    (checkCurrentNumericProbes G w generators && (T.commands w).all fun a =>
      checkFinalNumericProbes generators (prepareExposureValues G w (CommandBatch.prepare T a).exposed)) =
      checkProbes (numericModel T) weight G w generators := by
  unfold checkProbes
  change _ = (currentCap :: (T.commands w).map (fun a => exposureForm (commandExposure T a))).all
    (fun wgt => checkProbeEntries weight G w generators
      (((numericModel T).coordinates w).map fun coord => (coord, wgt coord)))
  rw [checkCurrentNumericProbes_eq T G w generators]
  simp only [checkFinalNumericProbes_eq, List.all_cons, List.all_map, Function.comp_def]

private def numericDerivativeValues (G : SpanData I (NumericCoordinate I) (Option Int) v)
    {w u : I.View} (exposure : Vector (Weight × Weight) (G.count w)) (incoming : ReturnColumns I w u)
    (g : Fin (G.count w)) : NumericCoordinate I u → Weight × Weight
  | none => exposure[g.val]
  | some t =>
    let entries := incoming.getD t []
    let total side := observeReturn entries (generatorAt weight G w g side)
    (total .left, total .right)

private theorem checkNumericDerivatives_iff (T : Table p) (G : SpanData I (NumericCoordinate I) (Option Int) v)
    {w : I.View} (a : I.Command w) [Hashable (I.Response a)] (r : I.Response a)
    (gs : List (Fin (G.count w))) :
    checkDerivatives (numericModel T) weight G a r
      (numericDerivativeValues G (prepareExposureValues G w (CommandBatch.prepare T a).exposed)
        (returningByTarget (CommandBatch.prepare T a) r)) gs = true ↔
      ∀ g ∈ gs, (numericModel T).advance (Summary.edge T a r) (generatorAt weight G w g) =
        expand weight G (I.next r) (weight ∘ G.derivative a r g) := by
  apply checkDerivatives_iff (numericModel T) weight G a r (Summary.edge T a r)
  intro g target
  cases target with
  | none =>
    change _ = ((numericModel T).observe (exposureForm (Summary.edge T a r).exposed) _,
      (numericModel T).observe (exposureForm (Summary.edge T a r).exposed) _)
    rw [funext (Summary.edge_exposed T a r)]
    exact prepareExposureValues_get T G a g
  | some t =>
    simp only [numericDerivativeValues, observeReturn_eq, LinearModel.advance, observe_returnFees]

private def booleanDerivativeValues {reasons : List I.Terminal}
    (G : SpanData I (BooleanCoordinate I reasons) Bool v) {w u : I.View}
    (historical : ReasonValues I (G.count w)) (incoming : ReturnColumns I w u)
    (g : Fin (G.count w)) : BooleanCoordinate I reasons u → TruthValue × TruthValue
  | .inr z =>
    match historical[z.val]? with
    | none => (truth (G.generator w g .left (.inr z)), truth (G.generator w g .right (.inr z)))
    | some values =>
      let result := values[g.val]
      (truth result.1, truth result.2)
  | .inl t =>
    let sources := incoming.getD t []
    let live side := truth (sources.any fun (_, s, _) => G.generator w g side (.inl s))
    (live .left, live .right)

private theorem observe_returnSupport (T : Table p) (a : I.Command v) [Hashable (I.Response a)]
    (r : I.Response a) (t : I.State (I.next r)) {reasons : List I.Terminal}
    (x : BooleanCoordinate I reasons v → Bool) :
    (booleanModel T reasons).observe ((booleanModel T reasons).matrix (Summary.edge T a r) · (.inl t))
        (truth ∘ x) =
      truth (((returningByTarget (CommandBatch.prepare T a) r).getD t []).any
        fun (_, s, _) => x (.inl s)) := by
  have directly :
      (columnAt (returningByTarget (CommandBatch.prepare T a) r) t).any
          (fun (s, _) => x (.inl s)) =
        ((returningByTarget (CommandBatch.prepare T a) r).getD t []).any
          (fun (_, s, _) => x (.inl s)) := by
    simp [columnAt, List.any_map, Function.comp_def]
  rw [← directly]
  let mask : BooleanCoordinate I reasons v → Bool
    | .inl s => ((Summary.edge T a r).returns s t).isSome
    | .inr _ => false
  have column : ((booleanModel T reasons).matrix (Summary.edge T a r) · (.inl t)) = truth ∘ mask := by
    funext source
    cases source <;> rfl
  rw [column, boolean_observe]
  simp only [mask, Bool.and_false, any_false, Bool.or_false]
  apply congrArg truth
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true, Bool.and_eq_true, Prod.exists, Option.isSome_iff_exists]
  exact ⟨fun ⟨s, _, live, k, hit⟩ => ⟨s, k, (mem_returningByTarget T a r s t k).2 hit, live⟩,
    fun ⟨s, k, hit, live⟩ => ⟨s, T.allStates s, live, k, (mem_returningByTarget T a r s t k).1 hit⟩⟩

private theorem checkBooleanDerivatives_iff (T : Table p) (reasons : List I.Terminal)
    (G : SpanData I (BooleanCoordinate I reasons) Bool v)
    {w : I.View} (a : I.Command w) [Hashable (I.Response a)] (r : I.Response a)
    (gs : List (Fin (G.count w)))
    (registered : ∀ z, z ∈ stoppedByReason (CommandBatch.prepare T a) → z ∈ reasons) :
    checkDerivatives (booleanModel T reasons) truth G a r
      (booleanDerivativeValues G (prepareReasonValues G w (stoppedByReason (CommandBatch.prepare T a)) registered)
        (returningByTarget (CommandBatch.prepare T a) r)) gs = true ↔
      ∀ g ∈ gs, (booleanModel T reasons).advance (Summary.edge T a r) (generatorAt truth G w g) =
        expand truth G (I.next r) (truth ∘ G.derivative a r g) := by
  apply checkDerivatives_iff (booleanModel T reasons) truth G a r (Summary.edge T a r)
  intro g target
  cases target with
  | inl t =>
    let M := booleanModel T reasons
    let column (source : BooleanCoordinate I reasons w) : TruthValue :=
      M.matrix (Summary.edge T a r) source (.inl t)
    change _ = (M.observe column (truth ∘ G.generator w g .left),
      M.observe column (truth ∘ G.generator w g .right))
    rw [observe_returnSupport T a r t (G.generator w g .left),
      observe_returnSupport T a r t (G.generator w g .right)]
    rfl
  | inr z =>
    simp only [booleanDerivativeValues, prepareReasonValues_get]
    change _ = ((booleanModel T reasons).observe (truth ∘ reasonForm (Summary.edge T a r).reasons z)
        (truth ∘ G.generator w g .left),
      (booleanModel T reasons).observe (truth ∘ reasonForm (Summary.edge T a r).reasons z)
        (truth ∘ G.generator w g .right))
    rw [funext (Summary.edge_reasons T a r)]
    rw [observe_commandReason T a z (G.generator w g .left),
      observe_commandReason T a z (G.generator w g .right)]

    cases lookup : (stoppedByReason (CommandBatch.prepare T a))[z.val]? <;>
      simp only [Option.map_none, Option.map_some, reasonValuesRow, Vector.getElem_ofFn,
        columnAt, Std.HashMap.getD_eq_getD_getElem?, lookup, Option.getD_some, Option.getD_none,
        List.map_nil, reasonObservation, List.any_nil, Bool.or_false]

@[macro_inline] private def snapshots (left right : Root I v) : Side → Snapshot I v :=
  let leftSnapshot := left.snapshot
  let rightSnapshot := right.snapshot
  fun
  | .left => leftSnapshot
  | .right => rightSnapshot

private def numericPair (X : Side → Snapshot I v) : Side → NumericCoordinate I v → Weight :=
  numericState ∘ X

private def booleanPair (reasons : List I.Terminal) (X : Side → Snapshot I v) :
    Side → BooleanCoordinate I reasons v → TruthValue :=
  fun side => truth ∘ booleanState (X side)

variable [replyHash : ∀ {w} (a : I.Command w), Hashable (I.Response a)]

private theorem checkCommands_eq {A : Type i} (commands : List A) (numeric boolean : Bool)
    (numericFinal booleanFinal derivatives : A → Bool) :
    (numeric && boolean && commands.all (fun a => numericFinal a && booleanFinal a && derivatives a)) =
      (((numeric && commands.all numericFinal) && (boolean && commands.all booleanFinal)) &&
        commands.all derivatives) := by
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨⟨n, b⟩, checked⟩
    exact ⟨⟨⟨n, fun a hit => (checked a hit).1.1⟩, ⟨b, fun a hit => (checked a hit).1.2⟩⟩,
      fun a hit => (checked a hit).2⟩
  · rintro ⟨⟨⟨n, nFinal⟩, ⟨b, bFinal⟩⟩, d⟩
    exact ⟨⟨n, b⟩, fun a hit => ⟨⟨nFinal a hit, bFinal a hit⟩, d a hit⟩⟩

private theorem checkViewProbes_eq (T : Table p) (reasons : List I.Terminal)
    (N : SpanData I (NumericCoordinate I) (Option Int) v)
    (B : SpanData I (BooleanCoordinate I reasons) Bool v) (w : I.View)
    (numericGenerators : List (Fin (N.count w))) (booleanGenerators : List (Fin (B.count w)))
    (registered : ∀ (a : I.Command w) z, z ∈ stoppedByReason (CommandBatch.prepare T a) → z ∈ reasons)
    (derivatives : I.Command w → Bool) :
    (checkCurrentNumericProbes N w numericGenerators && checkCurrentBooleanProbes T reasons B w booleanGenerators &&
      (T.commands w).all fun a =>
        checkFinalNumericProbes numericGenerators (prepareExposureValues N w (CommandBatch.prepare T a).exposed) &&
        checkFinalBooleanProbes booleanGenerators
          (prepareReasonValues B w (stoppedByReason (CommandBatch.prepare T a)) (registered a)) && derivatives a) =
      ((checkProbes (numericModel T) weight N w numericGenerators &&
        checkProbes (booleanModel T reasons) truth B w booleanGenerators) &&
        (T.commands w).all derivatives) := by
  rw [checkCommands_eq, checkNumericProbes_eq, checkBooleanProbes_eq T reasons B w booleanGenerators registered]

/-- Check both root expressions, every declared derivative, and every current
and final probe against the supplied priced table. -/
def Certificate.check (T : Table p) (left right : Root I v) (C : Certificate T left right) :
    Bool :=
  let reasons := reasonRegistry T left right
  let initial := snapshots left right
  let numeric := numericModel T
  let boolean := booleanModel T reasons
  (checkRoot numeric weight C.numeric (numericPair initial) &&
    checkRoot boolean truth C.boolean (booleanPair reasons initial)) &&
  T.views.all fun w =>
    if C.numeric.count w = 0 ∧ C.boolean.count w = 0 then true else
      let numericGenerators := List.finRange (C.numeric.count w)
      let booleanGenerators := List.finRange (C.boolean.count w)
      checkCurrentNumericProbes C.numeric w numericGenerators &&
      checkCurrentBooleanProbes T reasons C.boolean w booleanGenerators &&
      (T.commands w).all fun a =>
        let batch := CommandBatch.prepare T a
        let exposure := prepareExposureValues C.numeric w batch.exposed
        let historical := prepareReasonValues C.boolean w (stoppedByReason batch)
          (stoppedByReason_inRegistry T left right a)
        checkFinalNumericProbes numericGenerators exposure &&
        checkFinalBooleanProbes booleanGenerators historical &&
        (T.responses a).all fun r =>
          let returning := returningByTarget batch r
          checkDerivatives numeric weight C.numeric a r
            (numericDerivativeValues C.numeric exposure returning) numericGenerators &&
          checkDerivatives boolean truth C.boolean a r
            (booleanDerivativeValues C.boolean historical returning) booleanGenerators

private theorem Certificate.check_iff {T : Table p} {left right : Root I v}
    (C : Certificate T left right) : C.check T left right = true ↔
      SpanValid (numericModel T) weight C.numeric T (numericPair (snapshots left right)) ∧
      SpanValid (booleanModel T (reasonRegistry T left right)) truth C.boolean T
        (booleanPair (reasonRegistry T left right) (snapshots left right)) := by
  simp only [Certificate.check, checkViewProbes_eq, Bool.and_eq_true, checkRoot_iff, List.all_eq_true]
  constructor
  · rintro ⟨⟨numericRoot, booleanRoot⟩, view⟩
    refine ⟨⟨numericRoot, ?_⟩, ⟨booleanRoot, ?_⟩⟩
    · intro w g
      have atView := view w (T.allViews w)
      have nonempty : ¬ (C.numeric.count w = 0 ∧ C.boolean.count w = 0) :=
        fun counts => (Nat.not_lt_zero g.val) (counts.1 ▸ g.isLt)
      rw [if_neg nonempty] at atView
      simp only [Bool.and_eq_true, List.all_eq_true, checkProbes_iff, checkNumericDerivatives_iff,
        checkBooleanDerivatives_iff, List.mem_finRange, true_implies] at atView
      exact ⟨atView.1.1 g, fun a r => (atView.2 a (T.allCommands a) r (T.allResponses r)).1 g⟩
    · intro w g
      have atView := view w (T.allViews w)
      have nonempty : ¬ (C.numeric.count w = 0 ∧ C.boolean.count w = 0) :=
        fun counts => (Nat.not_lt_zero g.val) (counts.2 ▸ g.isLt)
      rw [if_neg nonempty] at atView
      simp only [Bool.and_eq_true, List.all_eq_true, checkProbes_iff, checkNumericDerivatives_iff,
        checkBooleanDerivatives_iff, List.mem_finRange, true_implies] at atView
      exact ⟨atView.1.2 g, fun a r => (atView.2 a (T.allCommands a) r (T.allResponses r)).2 g⟩
  · rintro ⟨numeric, boolean⟩
    refine ⟨⟨numeric.1, boolean.1⟩, ?_⟩
    intro w _
    by_cases empty : C.numeric.count w = 0 ∧ C.boolean.count w = 0
    · rw [if_pos empty]
    · rw [if_neg empty]
      simp only [Bool.and_eq_true, List.all_eq_true, checkProbes_iff, checkNumericDerivatives_iff,
        checkBooleanDerivatives_iff, List.mem_finRange, true_implies]
      exact ⟨⟨fun g => (numeric.2 w g).1, fun g => (boolean.2 w g).1⟩, fun a _ r _ =>
        ⟨fun g => (numeric.2 w g).2 a r, fun g => (boolean.2 w g).2 a r⟩⟩

omit replyHash in
private theorem matching_probe (T : Table p) {X Y : Snapshot I v}
    {F G : Residual I v} {cap : Nat} (hX : X.Correct cap F) (hY : Y.Correct cap G)
    (probe : Probe I v) (eq : probe.eval T X cap = probe.eval T Y cap) :
    probe.query.Holds p cap F ↔ probe.query.Holds p cap G := by
  rw [← Probe.eval_correct T hX probe, ← Probe.eval_correct T hY probe, eq]

omit replyHash in
private theorem queries_agree (T : Table p) {left right : Root I v}
    (C : Certificate T left right)
    (numeric : SpanValid (numericModel T) weight C.numeric T (numericPair (snapshots left right)))
    (boolean : SpanValid (booleanModel T (reasonRegistry T left right)) truth C.boolean T
      (booleanPair (reasonRegistry T left right) (snapshots left right)))
    (cap : Nat) {w : I.View} (q : Query I w)
    (X : Side → Snapshot I w) (F : Side → Residual I w)
    (hX : ∀ side, (X side).Correct cap (F side))
    (hSeen : ∀ side, Covers (reasonRegistry T left right) (X side))
    (hWithin : ∀ side, (F side).priorWithin → Within (F side).history cap)
    (nSpan : containsPair weight C.numeric w (numericPair X))
    (bSpan : containsPair truth C.boolean w (booleanPair (reasonRegistry T left right) X)) :
    q.Holds p cap (F .left) ↔ q.Holds p cap (F .right) := by
  induction q with
  | live =>
    have obs := SpanValid.observe_pair (booleanModel T _) truth C.boolean boolean bSpan
      (wgt := truth ∘ liveMask) (by simp [booleanModel])
    apply matching_probe T (hX .left) (hX .right) .live
    apply truth_injective
    simpa only [Probe.eval, booleanPair, boolean_live] using obs
  | seen z =>
    by_cases listed : z ∈ reasonRegistry T left right
    · let key : ReasonKey I (reasonRegistry T left right) := ⟨z, listed⟩
      have obs := SpanValid.observe_pair (booleanModel T _) truth C.boolean boolean bSpan
        (wgt := truth ∘ currentReason key) (by
          apply List.mem_cons_of_mem
          apply List.mem_append_left
          exact List.mem_map_of_mem (List.mem_attach _ key))
      apply matching_probe T (hX .left) (hX .right) (.seen z)
      apply truth_injective
      simpa only [Probe.eval, booleanPair, boolean_currentReason] using obs
    · have absent (side : Side) : ¬ (F side).seen z :=
        fun hit => listed (hSeen side z (((hX side).2.1 z).2 hit))
      exact ⟨fun hit => (absent .left hit).elim, fun hit => (absent .right hit).elim⟩
  | within =>
    have obs := SpanValid.observe_pair (numericModel T) weight C.numeric numeric nSpan
      (wgt := currentCap) (by exact List.mem_cons_self)
    have eq := exposureWithin_of_eq cap (by
      simpa only [numericPair, Function.comp_apply, numeric_currentCap] using obs)
    have equivalence (side : Side) :
        ((X side).exposure.all fun k => decide (k ≤ cap)) = true ↔
          (F side).priorWithin ∧ Within (F side).history cap :=
      (hX side).2.2.trans ⟨fun h => ⟨h, hWithin side h⟩, And.left⟩
    exact (equivalence .left).symm.trans (eq.trans (equivalence .right))
  | sourceAt a z =>
    by_cases listed : z ∈ reasonRegistry T left right
    · let key : ReasonKey I (reasonRegistry T left right) := ⟨z, listed⟩
      have obs := SpanValid.observe_pair (booleanModel T _) truth C.boolean boolean bSpan
        (wgt := truth ∘ reasonForm (commandReasons T a) key) (by
          apply List.mem_cons_of_mem
          apply List.mem_append_right
          exact List.mem_flatMap.2 ⟨a, T.allCommands a, List.mem_map_of_mem (List.mem_attach _ key)⟩)
      apply matching_probe T (hX .left) (hX .right) (.sourceAt a z)
      apply truth_injective
      simpa only [Probe.eval, booleanPair, boolean_reason] using obs
    · have absent (side : Side) : ¬ ReasonAt (F side) a z := fun hit =>
        listed (addReason_covers T (hSeen side) (fun s _ => listed_commandReason T left right a s)
          z ((Probe.eval_correct T (hX side) (.sourceAt a z)).2 hit))
      exact ⟨fun hit => (absent .left hit).elim, fun hit => (absent .right hit).elim⟩
  | withinAfter a =>
    have obs := SpanValid.observe_pair (numericModel T) weight C.numeric numeric nSpan
      (wgt := exposureForm (commandExposure T a)) (by
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (T.allCommands a)))
    have eq := exposureWithin_of_eq cap (by
      simpa only [numericPair, Function.comp_apply, numeric_exposure] using obs)
    exact (Probe.eval_correct T (hX .left) (.withinAfter a)).symm.trans
      (eq.trans (Probe.eval_correct T (hX .right) (.withinAfter a)))
  | follow a r tail ih =>
    have nextNumeric := SpanValid.advance_pair (numericModel T) weight C.numeric numeric nSpan a r
    have nextBoolean := SpanValid.advance_pair (booleanModel T _) truth C.boolean boolean bSpan a r
    rw [numericPair, numeric_replayStep] at nextNumeric
    change containsPair truth C.boolean (I.next r)
      ((booleanModel T _).advance (Summary.edge T a r) (fun side => truth ∘ booleanState (X side))) at nextBoolean
    rw [boolean_replayStep] at nextBoolean
    let edge := Effect.edge p a r
    have currentHistory (side : Side) :
        (edge.apply cap (F side)).priorWithin → Within (edge.apply cap (F side)).history cap := by
      rintro ⟨_, bound⟩ t k ⟨s, past, fee, reached, row, rfl⟩
      exact bound s past reached fee ⟨.inl ⟨r, t⟩, row⟩
    have child := ih (fun side => replayStep T (X side) a r) (fun side => edge.apply cap (F side))
      (fun side => Summary.apply_correct T (Summary.edge_correct T a r) (hX side))
      (fun side => replayStep_covers T (hSeen side) a r) currentHistory nextNumeric nextBoolean
    exact (Word.query_holds (Word.edge a r) cap tail (F .left)).trans
      (child.trans (Word.query_holds (Word.edge a r) cap tail (F .right)).symm)

/-- A successful check establishes every typed spine query at every natural cap
for the two admitted roots. -/
theorem Certificate.check_agree {T : Table p} {left right : Root I v}
    (C : Certificate T left right) (accepts : C.check T left right = true) (cap : Nat) :
    Agree p cap (left.residual cap) (right.residual cap) := by
  obtain ⟨numeric, boolean⟩ := C.check_iff.1 accepts
  let F : Side → Residual I v := fun
    | .left => includeInitial (left.residual cap) cap
    | .right => includeInitial (right.residual cap) cap
  have correct : ∀ side, (snapshots left right side).Correct cap (F side)
    | .left => left.snapshot_correct cap
    | .right => right.snapshot_correct cap
  have covers : ∀ side, Covers (reasonRegistry T left right) (snapshots left right side)
    | .left => (root_covers T left right).1
    | .right => (root_covers T left right).2
  have within : ∀ side, (F side).priorWithin → Within (F side).history cap
    | .left => And.right
    | .right => And.right
  intro q
  have agreement := queries_agree T C numeric boolean cap q (snapshots left right) F
    correct covers within (SpanValid.initial_pair (numericModel T) weight C.numeric numeric)
    (SpanValid.initial_pair (booleanModel T _) truth C.boolean boolean)
  exact (includeInitial_query cap (left.residual cap) q).symm.trans
    (agreement.trans (includeInitial_query cap (right.residual cap) q))

/-- A successful check suffices for every finite branching client at every
natural cap, preserving both verdicts, source reasons and all-run affordability. -/
theorem Certificate.check_sound {T : Table p} {left right : Root I v} {depth : Nat}
    (C : Certificate T left right) (accepts : C.check T left right = true)
    (cap : Nat) (client : Client I depth v) :
    ClientAgree p cap (left.residual cap) (right.residual cap) client :=
  Agree.client p cap client _ _ (C.check_agree accepts cap)

end Minerva.Transition.AllCapPairedSpan

/-- info: 'Minerva.Transition.AllCapPairedSpan.Certificate.check_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapPairedSpan.Certificate.check_agree

/-- info: 'Minerva.Transition.AllCapPairedSpan.Certificate.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapPairedSpan.Certificate.check_sound
