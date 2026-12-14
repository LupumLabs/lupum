import Issy.Bisimulation.Quotient

/-! Modal readout of a finite certificate, even on infinite carriers.
Validity covers every reply but permits irrelevant citations. Only the
mover's target matters when deciding which conjuncts to retain. -/

namespace Issy.Bisimulation.Readout

open MinervaOrder.Spine

variable {L R A : Type*} {T : LTS L A} {U : LTS R A} {G : SpoilerGraph L R A}

/-- Only labelled steps increase modal depth. -/
def depth : Formula A → ℕ
  | .tt => 0
  | .neg φ => depth φ
  | .and φ ψ => max (depth φ) (depth ψ)
  | .dia _ φ => depth φ + 1

/-- States still agreeing after n rounds agree on every formula of depth at most n. -/
theorem invariant {p : L} {q : R} {n : ℕ} (agree : ¬ApartAt T U n p q)
    (φ : Formula A) (bound : depth φ ≤ n) : Sat T p φ ↔ Sat U q φ := by
  induction φ generalizing p q n with
  | tt => exact Iff.rfl
  | neg _ ih => exact not_congr (ih agree bound)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ agree (max_le_iff.mp bound).1) (ih₂ agree (max_le_iff.mp bound).2)
  | dia a φ ih =>
    have h : ¬ApartAt T U (depth φ + 1) p q := fun h => agree (h.mono bound)
    constructor
    · rintro ⟨s, step, sat⟩
      by_contra none
      apply h
      refine ApartAt.left step fun t reply => ?_
      by_contra no
      exact none ⟨t, reply, (ih no le_rfl).mp sat⟩
    · rintro ⟨t, step, sat⟩
      by_contra none
      apply h
      refine ApartAt.right step fun s reply => ?_
      by_contra no
      exact none ⟨s, reply, (ih no le_rfl).mpr sat⟩

private theorem depth_conj_le (xs : List (Formula A)) (n : ℕ) :
    depth (.conj xs) ≤ n ↔ ∀ φ ∈ xs, depth φ ≤ n := by
  induction xs with
  | nil => simp [Formula.conj, depth]
  | cons x xs ih =>
    change max (depth x) (depth (.conj xs)) ≤ n ↔ _
    simp [ih]

/-- A left move needs the same left target in each cited row. A right
move needs the same right target. No enumeration of successors is needed. -/
def aligned [DecidableEq L] [DecidableEq R] :
    Challenge L R A → Record L R A → Bool
  | .left _ t, r => decide (r.left = t)
  | .right _ t, r => decide (r.right = t)

/-- Select conjuncts using only the challenge and the cited row. -/
abbrev Selector (L R A : Type*) := Challenge L R A → Record L R A → Bool

private def children (G : SpoilerGraph L R A) (keep : Selector L R A) (r : Record L R A) :=
  r.replies.filter fun j => keep r.challenge (G.records.getD j r)

private def move (c : Challenge L R A) (xs : List (Formula A)) : Formula A :=
  match c with
  | .left a _ => .dia a (.conj xs)
  | .right a _ => .neg (.dia a (.conj (xs.map Formula.neg)))

/-- Logical unfolding of a shared graph. Defaults totalize malformed rows.
Only earlier citations occur in a valid graph. -/
def formula (G : SpoilerGraph L R A) (keep : Selector L R A) (i : ℕ) : Formula A :=
  if hi : i < G.records.length then
    let r := G.records[i]
    move r.challenge ((children G keep r).map fun j =>
      if _h : j < i then formula G keep j else .tt)
  else .tt
termination_by i

private theorem expand (valid : G.Valid T U) (keep : Selector L R A)
    {i : ℕ} (hi : i < G.records.length) :
    formula G keep i = move G.records[i].challenge
      ((children G keep G.records[i]).map (formula G keep)) := by
  rw [formula, dif_pos hi]
  apply congrArg (move G.records[i].challenge)
  apply List.map_congr_left
  intro j hj
  obtain ⟨_, prior, _⟩ := (valid.1 i hi).2.1 j (List.mem_filter.mp hj).1
  exact dif_pos prior

/-- Ordered unfiltered readout for a writer that consumes every citation. -/
theorem formula_all (valid : G.Valid T U) (i : ℕ) (hi : i < G.records.length) :
    let r := G.records[i]
    let xs := r.replies.map (formula G (fun _ _ => true))
    formula G (fun _ _ => true) i = match r.challenge with
      | .left a _ => .dia a (.conj xs)
      | .right a _ => .neg (.dia a (.conj (xs.map Formula.neg))) := by
  dsimp only
  rw [expand valid _ hi]
  simp [children, -List.map_map]
  cases G.records[i].challenge <;> rfl

private theorem depth_move (c : Challenge L R A) (xs : List (Formula A)) (n : ℕ) :
    depth (move c xs) ≤ n + 1 ↔ ∀ φ ∈ xs, depth φ ≤ n := by
  cases c <;> simp [move, depth, depth_conj_le]

private theorem member {keep : Selector L R A} {r : Record L R A} {j : ℕ}
    (hj : j < G.records.length) :
    j ∈ children G keep r ↔ j ∈ r.replies ∧ keep r.challenge G.records[j] = true := by
  simp [children, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Any deletion of citations respects the graph's upper bound on depth. -/
theorem depth_le (valid : G.Valid T U) (keep : Selector L R A) (i : ℕ)
    (hi : i < G.records.length) : depth (formula G keep i) ≤ G.records[i].depth := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨pos, earlier, _⟩ := valid.1 i hi
    obtain ⟨n, hn⟩ : ∃ n, G.records[i].depth = n + 1 := ⟨_, Nat.succ_pred_eq_of_pos pos |>.symm⟩
    rw [expand valid keep hi, hn, depth_move]
    intro φ hφ
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
    obtain ⟨bound, prior, lt⟩ := earlier j (List.mem_filter.mp hj).1
    exact (ih j prior bound).trans (by omega)

/-- Correctness needs no uniqueness or exact height. A citation unrelated
to a real defender move is harmless if it has the right mover target. -/
theorem separates [DecidableEq L] [DecidableEq R] (valid : G.Valid T U) (keep : Selector L R A)
    (policy : ∀ i (hi : i < G.records.length) j (hj : j < G.records.length),
      j ∈ G.records[i].replies →
      keep G.records[i].challenge G.records[j] = aligned G.records[i].challenge G.records[j])
    (i : ℕ) (hi : i < G.records.length) :
    Sat T G.records[i].left (formula G keep i) ∧ ¬Sat U G.records[i].right (formula G keep i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    obtain ⟨_, earlier, cover⟩ := valid.1 i hi
    have kept (j : ℕ) (hj : j < G.records.length) (cited : j ∈ G.records[i].replies) :
        j ∈ children G keep G.records[i] ↔ aligned G.records[i].challenge G.records[j] = true := by
      rw [member hj, policy i hi j hj cited, and_iff_right cited]
    rw [expand valid keep hi]
    cases hc : G.records[i].challenge with
    | left a t =>
      obtain ⟨step, all⟩ := cover.1 a t hc
      refine ⟨⟨t, step, (sat_conj T t _).mpr ?_⟩, ?_⟩
      · intro φ hφ
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hφ
        have cited := (List.mem_filter.mp hj).1
        obtain ⟨bound, prior, _⟩ := earlier j cited
        have key := (kept j bound cited).mp hj
        rw [hc, aligned, decide_eq_true_eq] at key
        rw [← key]
        exact (ih j prior bound).1
      · rintro ⟨y, reply, sat⟩
        obtain ⟨j, hj, bound, key, eq⟩ := all y reply
        have mem := (kept j bound hj).mpr (by simp [hc, aligned, key])
        have bad := (sat_conj U y _).mp sat _ (List.mem_map.mpr ⟨j, mem, rfl⟩)
        rw [← eq] at bad
        exact (ih j (earlier j hj).choose_spec.1 bound).2 bad
    | right a t =>
      obtain ⟨step, all⟩ := cover.2 a t hc
      constructor
      · rintro ⟨x, reply, sat⟩
        obtain ⟨j, hj, bound, eq, key⟩ := all x reply
        have mem := (kept j bound hj).mpr (by simp [hc, aligned, key])
        have bad := (sat_conj T x _).mp sat _ (List.mem_map.mpr
          ⟨_, List.mem_map.mpr ⟨j, mem, rfl⟩, rfl⟩)
        rw [← eq] at bad
        exact bad (ih j (earlier j hj).choose_spec.1 bound).1
      · intro neg
        refine neg ⟨t, step, (sat_conj U t _).mpr ?_⟩
        intro φ hφ
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hψ
        have cited := (List.mem_filter.mp hj).1
        obtain ⟨bound, prior, _⟩ := earlier j cited
        have key := (kept j bound cited).mp hj
        rw [hc, aligned, decide_eq_true_eq] at key
        rw [← key]
        exact (ih j prior bound).2

/-- For an exact graph, the unfiltered conjunction used by Or is sound. -/
theorem exact_separates (exactGraph : Quotient.Exact T U G)
    (i : ℕ) (hi : i < G.records.length) :
    let φ := formula G (fun _ _ => true) i
    Sat T G.records[i].left φ ∧ ¬Sat U G.records[i].right φ := by
  classical
  apply separates exactGraph.valid
  intro k hk j hj cited
  obtain ⟨_, legal⟩ := exactGraph.legal k hk j cited
  cases c : G.records[k].challenge <;> rw [c, Quotient.Responds] at legal <;>
    simp [aligned, legal.1]

private theorem fold_bound (xs : List ℕ) {n z : ℕ} (start : z ≤ n)
    (each : ∀ x ∈ xs, x ≤ n) : xs.foldl max z ≤ n := by
  induction xs generalizing z with
  | nil => exact start
  | cons x xs ih =>
    exact ih (max_le start (each x (by simp))) fun y hy => each y (by simp [hy])

/-- Exact serialized height is the modal depth of the unfiltered readout,
even if another formula separates the same pair earlier. -/
theorem exact_depth (h : Quotient.Exact T U G) (i : ℕ) (hi : i < G.records.length) :
    depth (formula G (fun _ _ => true) i) = G.records[i].depth := by
  apply le_antisymm (depth_le h.valid _ i hi)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [expand h.valid _ hi, h.depth i hi, Nat.add_comm]
    generalize hx : (children G (fun _ _ => true) G.records[i]).map _ = xs
    have pos : 0 < depth (move G.records[i].challenge xs) := by
      cases G.records[i].challenge <;> simp [move, depth]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have bound := (depth_move G.records[i].challenge xs n).mp hn.le
    rw [hn, Nat.succ_le_succ_iff]
    apply fold_bound _ (Nat.zero_le _)
    intro d hd
    obtain ⟨j, cited, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hj, prior, _⟩ := (h.valid.1 i hi).2.1 j cited
    rw [List.getElem?_eq_getElem hj]
    apply (ih j prior hj).trans
    apply bound
    rw [← hx]
    exact List.mem_map.mpr ⟨j, (member hj).mpr ⟨cited, rfl⟩, rfl⟩

private theorem degree {X : Type*} [Fintype X] (V : LTS X A) : LTS.DegreeLE V (Fintype.card X) := by
  classical
  intro s a
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

private theorem graph_at [Fintype L] [Fintype R] {p : L} {q : R} {n : ℕ}
    (apart : ApartAt T U n p q) :
    ∃ G : SpoilerGraph L R A, ∃ valid : G.Valid T U,
      (G.records[G.root]'valid.2).left = p ∧ (G.records[G.root]'valid.2).right = q ∧
      G.records.length ≤ Fintype.card L * Fintype.card R ∧ (G.records[G.root]'valid.2).depth ≤ n := by
  obtain ⟨G, valid, left, right, size, _, _, least, _⟩ :=
    SpoilerGraph.exists_valid (b := Fintype.card L + Fintype.card R)
      (fun s a => (degree T s a).trans (Nat.le_add_right _ _))
      (fun s a => (degree U s a).trans (Nat.le_add_left _ _)) apart.apart
  exact ⟨G, valid, left, right, size, least n apart⟩

/-- On finite systems, the first distinguishing round is precisely the
least modal depth. The forward direction reads a bounded shared graph. -/
theorem apartAt_iff_separator [Fintype L] [Fintype R] {p : L} {q : R} {n : ℕ} :
    ApartAt T U n p q ↔ ∃ φ, depth φ ≤ n ∧ Sat T p φ ∧ ¬Sat U q φ := by
  constructor
  · intro apart
    classical
    obtain ⟨G, valid, left, right, _, bound⟩ := graph_at apart
    refine ⟨formula G aligned G.root, (depth_le valid _ _ valid.2).trans bound, ?_⟩
    rw [← left, ← right]
    exact separates valid aligned (by intros; rfl) _ valid.2
  · rintro ⟨φ, le, yes, no⟩
    by_contra agree
    exact no ((invariant agree φ le).mp yes)

private theorem image_sat {X : Type*} {V : LTS X A} {f : L → X}
    (image : Quotient.ExactImage T V f) (p : L) (φ : Formula A) :
    Sat T p φ ↔ Sat V (f p) φ := by
  have sim : Bisimulation T V (fun s x => f s = x) := by
    constructor
    · rintro s _ rfl a t step
      exact ⟨f t, (image s a _).mpr ⟨t, step, rfl⟩, rfl⟩
    · intro x s eq a y step
      change f s = x at eq
      subst x
      exact (image s a y).mp step
  exact sim.sat_iff rfl φ

/-- Even for infinitely branching systems, exact finite images suffice to
certify a modal difference. The new separator is no deeper than the input.
Only the image sizes enter the record bound. -/
theorem finite_image_readout {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {V : LTS X A} {W : LTS Y A} {f : L → X} {g : R → Y}
    (left : Quotient.ExactImage T V f) (right : Quotient.ExactImage U W g)
    {p : L} {q : R} {φ : Formula A} (yes : Sat T p φ) (no : ¬Sat U q φ) :
    ∃ H : SpoilerGraph X Y A, ∃ valid : H.Valid V W,
      (H.records[H.root]'valid.2).left = f p ∧ (H.records[H.root]'valid.2).right = g q ∧
      H.records.length ≤ Fintype.card X * Fintype.card Y ∧
      (H.records[H.root]'valid.2).depth ≤ depth φ ∧
      let ψ := formula H aligned H.root
      depth ψ ≤ depth φ ∧ Sat T p ψ ∧ ¬Sat U q ψ := by
  have apart : ApartAt V W (depth φ) (f p) (g q) :=
    apartAt_iff_separator.mpr
      ⟨φ, le_rfl, (image_sat left p _).mp yes, fun h => no ((image_sat right q _).mpr h)⟩
  obtain ⟨H, valid, x, y, size, bound⟩ := graph_at apart
  refine ⟨H, valid, x, y, size, bound, (depth_le valid _ _ valid.2).trans bound, ?_⟩
  rw [image_sat left, image_sat right, ← x, ← y]
  exact separates valid aligned (by intros; rfl) _ valid.2

/-! ## Finite observations without a global quotient -/

universe v
section View

variable {B : Type v} {X Y : Type*} {S : LTS L B} {W : LTS R B}
  {V : LTS X B} {Z : LTS Y B}

private theorem match_steps {n : ℕ} {p : L} {x : X} (h : ¬ApartAt S V (n + 1) p x) :
    (∀ a s, S.step p a s → ∃ t, V.step x a t ∧ ¬ApartAt S V n s t) ∧
    (∀ a t, V.step x a t → ∃ s, S.step p a s ∧ ¬ApartAt S V n s t) := by
  simpa [apartAt_succ_iff] using h

private theorem transfer {n : ℕ} {p : L} {q : R} {x : X} {y : Y}
    (apart : ApartAt S W n p q) (left : ¬ApartAt S V n p x) (right : ¬ApartAt W Z n q y) :
    ApartAt V Z n x y := by
  induction apart generalizing x y with
  | left step _ ih =>
    obtain ⟨t, move, ht⟩ := (match_steps left).1 _ _ step
    apply ApartAt.left move
    intro z reply
    obtain ⟨u, answer, hu⟩ := (match_steps right).2 _ _ reply
    exact ih u answer ht hu
  | right step _ ih =>
    obtain ⟨t, move, ht⟩ := (match_steps right).1 _ _ step
    apply ApartAt.right move
    intro z reply
    obtain ⟨u, answer, hu⟩ := (match_steps left).2 _ _ reply
    exact ih u answer hu ht

private def row (V : LTS X B) (x : X) : B → Set X := fun a => {y | V.step x a y}

/-- Each new state names a set of old successors per label. An old state
can itself be named by its row, so no tag or layer index is needed. -/
private def next (V : LTS X B) : LTS (B → Set X) B :=
  ⟨fun r a t => ∃ x ∈ r a, row V x = t⟩

private theorem row_agrees {n : ℕ} {p : L} {x : X} (h : ¬ApartAt S V n p x) :
    ¬ApartAt S (next V) n p (row V x) := by
  induction n generalizing p x with
  | zero => exact fun bad => by cases bad
  | succ n ih =>
    intro bad
    cases bad with
    | left step all =>
      obtain ⟨t, move, ht⟩ := (match_steps h).1 _ _ step
      exact ih ht (all _ ⟨t, move, rfl⟩)
    | right step all =>
      obtain ⟨t, move, rfl⟩ := step
      obtain ⟨s, answer, hs⟩ := (match_steps h).2 _ _ move
      exact ih hs (all s answer)

private def project (S : LTS L B) (f : L → X) (p : L) : B → Set X :=
  fun a => {x | ∃ s, S.step p a s ∧ f s = x}

private theorem project_agrees {n : ℕ} {f : L → X}
    (h : ∀ p, ¬ApartAt S V n p (f p)) (p : L) :
    ¬ApartAt S (next V) (n + 1) p (project S f p) := by
  intro bad
  cases bad with
  | @left _ _ _ _ s step all =>
    exact row_agrees (h s) (all _ ⟨f s, ⟨s, step, rfl⟩, rfl⟩)
  | right step all =>
    obtain ⟨_, ⟨s, move, rfl⟩, rfl⟩ := step
    exact row_agrees (h s) (all s move)

/-- One finite system represents both carriers up to a fixed round.
The alphabet is finite. Neither branching nor the carriers need be finite. -/
theorem finite_view [Finite B] (S : LTS L B) (W : LTS R B) (n : ℕ) :
    ∃ (X : Type v) (V : LTS X B) (f : L → X) (g : R → X), Finite X ∧
      (∀ p, ¬ApartAt S V n p (f p)) ∧ (∀ q, ¬ApartAt W V n q (g q)) := by
  induction n with
  | zero =>
    refine ⟨ULift.{v} Unit, ⟨fun _ _ _ => False⟩, fun _ => ⟨()⟩, fun _ => ⟨()⟩,
      inferInstance, ?_, ?_⟩ <;> intro _ h <;> cases h
  | succ n ih =>
    obtain ⟨X, V, f, g, fin, left, right⟩ := ih
    exact ⟨B → Set X, next V, project S f, project W g, inferInstance,
      project_agrees left, project_agrees right⟩

/-- Finite labels suffice for a bounded-depth Hennessy-Milner theorem.
The graph is on the finite view. Its formula separates the original pair. -/
theorem finite_label_separator [Finite B] {n : ℕ} {p : L} {q : R} :
    ApartAt S W n p q ↔ ∃ φ, depth φ ≤ n ∧ Sat S p φ ∧ ¬Sat W q φ := by
  constructor
  · intro apart
    obtain ⟨X, V, f, g, fin, left, right⟩ := finite_view S W n
    letI := Fintype.ofFinite X
    obtain ⟨φ, le, yes, no⟩ := apartAt_iff_separator.mp (transfer apart (left p) (right q))
    exact ⟨φ, le, (invariant (left p) φ le).mpr yes, fun h => no ((invariant (right q) φ le).mp h)⟩
  · rintro ⟨φ, le, yes, no⟩
    by_contra agree
    exact no ((invariant agree φ le).mp yes)

end View

/-! ## Limits of certificate and formula readout -/

/-- A single extra citation can destroy naive readout. Both challenges
move to a dead end. The second row cites the first, requiring another step
from that dead end. The abstract validity check allows this. -/
theorem coverage_alone_insufficient :
    ∃ (V W : LTS Bool Unit) (G : SpoilerGraph Bool Bool Unit),
      G.Valid V W ∧ ¬Sat V true (formula G (fun _ _ => true) G.root) ∧
      Sat V true (formula G aligned G.root) ∧ ¬Sat W false (formula G aligned G.root) ∧
      ∃ hi : G.root < G.records.length,
        G.records[G.root].left = true ∧ G.records[G.root].right = false := by
  let V : LTS Bool Unit := ⟨fun x _ y => x = true ∧ y = false⟩
  let W : LTS Bool Unit := ⟨fun _ _ _ => False⟩
  let G : SpoilerGraph Bool Bool Unit :=
    ⟨[⟨true, true, .left () false, [], 1⟩, ⟨true, false, .left () false, [0], 2⟩], 1⟩
  have valid : G.Valid V W := by
    refine ⟨?_, by decide⟩
    intro i hi
    have : i = 0 ∨ i = 1 := by simp [G] at hi; omega
    rcases this with rfl | rfl <;>
      simp [SpoilerGraph.ValidAt, SpoilerGraph.Earlier, SpoilerGraph.Covers, G, V, W]
  have good := separates valid aligned (by intros; rfl) _ valid.2
  refine ⟨V, W, G, valid, ?_, good.1, good.2, valid.2, rfl, rfl⟩
  rw [expand valid _ valid.2]
  have leaf : formula G (fun _ _ => true) 0 = .dia () .tt := by
    rw [expand valid _ (by decide)]
    rfl
  change ¬Sat V true (.dia () (.and (formula G (fun _ _ => true) 0) .tt))
  rw [leaf]
  simp [Sat, V]

/-- Both roots have infinitely many concrete replies. A two-step formula
separates them, and both have exact two-state images, but no finite
spoiler graph on the original carriers can cite every reply. -/
theorem infinite_fan :
    ∃ (V W : LTS ℕ Unit) (X Y : LTS Bool Unit) (f : ℕ → Bool) (φ : Formula Unit),
      Quotient.ExactImage V X f ∧ Quotient.ExactImage W Y f ∧
      depth φ = 2 ∧ Sat V 0 φ ∧ ¬Sat W 0 φ ∧
      ¬∃ G : SpoilerGraph ℕ ℕ Unit, ∃ h : G.Valid V W,
        (G.records[G.root]'h.2).left = 0 ∧ (G.records[G.root]'h.2).right = 0 := by
  let V : LTS ℕ Unit := ⟨fun x _ y => x = 0 ∧ y ≠ 0⟩
  let W : LTS ℕ Unit := ⟨fun _ _ y => y ≠ 0⟩
  let X : LTS Bool Unit := ⟨fun x _ y => x = false ∧ y = true⟩
  let Y : LTS Bool Unit := ⟨fun _ _ y => y = true⟩
  let f := fun x : ℕ => decide (x ≠ 0)
  refine ⟨V, W, X, Y, f, .neg (.dia () (.dia () .tt)), ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro s a t
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨1, ⟨by simpa [f] using hx, by decide⟩, rfl⟩
    · rintro ⟨y, ⟨rfl, ne⟩, rfl⟩
      exact ⟨rfl, decide_eq_true ne⟩
  · intro s a t
    constructor
    · rintro rfl
      exact ⟨1, show (1 : ℕ) ≠ 0 by decide, rfl⟩
    · rintro ⟨y, ne, rfl⟩
      exact decide_eq_true ne
  · rintro ⟨x, ⟨_, ne⟩, y, ⟨eq, _⟩, _⟩
    exact ne eq
  · exact fun h => h ⟨1, by decide, 1, by decide, trivial⟩
  · rintro ⟨G, valid, left, _⟩
    have cover := (valid.1 G.root valid.2).2.2
    cases hc : (G.records[G.root]'valid.2).challenge with
    | left a t =>
      obtain ⟨n, fresh⟩ := Infinite.exists_notMem_finset
        (insert 0 (G.records.map Record.right).toFinset)
      obtain ⟨j, _, hj, _, eq⟩ := (cover.1 a t hc).2 n (fun eq => fresh (by simp [eq]))
      exact fresh (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_, List.getElem_mem hj, eq⟩)))
    | right a t =>
      obtain ⟨n, fresh⟩ := Infinite.exists_notMem_finset
        (insert 0 (G.records.map Record.left).toFinset)
      obtain ⟨j, _, hj, eq, _⟩ := (cover.2 a t hc).2 n ⟨left, fun eq => fresh (by simp [eq])⟩
      exact fresh (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨_, List.getElem_mem hj, eq⟩)))

private def ceiling : Formula ℕ → ℕ
  | .tt => 0
  | .neg φ => ceiling φ
  | .and φ ψ => max (ceiling φ) (ceiling ψ)
  | .dia a φ => max (a + 1) (ceiling φ)

private abbrev Star := Bool ⊕ Option ℕ

-- Both roots offer a loop state for each omitted label. Only the true
-- root can also choose a loop state offering the entire alphabet.
private def star : LTS Star ℕ where
  step
    | .inl b, a, .inr missing => a = 0 ∧ (b = true ∨ missing ≠ none)
    | .inl _, _, .inl _ => False
    | .inr missing, a, target => target = .inr missing ∧ missing ≠ some a

private theorem fresh (φ : Formula ℕ) {k : ℕ} (h : ceiling φ ≤ k) :
    Sat star (.inr none) φ ↔ Sat star (.inr (some k)) φ := by
  induction φ with
  | tt => exact Iff.rfl
  | neg _ ih => exact not_congr (ih h)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ (max_le_iff.mp h).1) (ih₂ (max_le_iff.mp h).2)
  | dia a φ ih =>
    have ne : k ≠ a := Nat.ne_of_gt (max_le_iff.mp h).1
    constructor
    · rintro ⟨_, ⟨rfl, _⟩, body⟩
      exact ⟨_, ⟨rfl, by simpa using ne⟩, (ih (max_le_iff.mp h).2).mp body⟩
    · rintro ⟨_, ⟨rfl, _⟩, body⟩
      exact ⟨_, ⟨rfl, by simp⟩, (ih (max_le_iff.mp h).2).mpr body⟩

/-- With infinitely many labels and replies, the first difference may
occur in round two even when all finitary formulas agree. -/
theorem infinite_alphabet :
    ∃ (S : LTS (Bool ⊕ Option ℕ) ℕ) (p q : Bool ⊕ Option ℕ),
      ApartAt S S 2 p q ∧ (¬ApartAt S S 1 p q) ∧ ∀ φ, Sat S p φ ↔ Sat S q φ := by
  refine ⟨star, .inl true, .inl false, ?_, ?_, ?_⟩
  · refine ApartAt.left (a := 0) (p' := .inr none) ⟨rfl, .inl rfl⟩ ?_
    rintro (b | _ | k) step
    · exact False.elim step
    · simp [star] at step
    · refine ApartAt.left (a := k) (p' := .inr none) ⟨rfl, by simp⟩ ?_
      exact fun _ reply => False.elim (reply.2 rfl)
  · intro bad
    cases bad with
    | left step all =>
      rename_i a s
      cases s with
      | inl => exact False.elim step
      | inr => exact ApartAt.zero (all (.inr (some 0)) ⟨step.1, .inr (by simp)⟩)
    | right step all =>
      rename_i a t
      cases t with
      | inl => exact False.elim step
      | inr => exact ApartAt.zero (all (.inr none) ⟨step.1, .inl rfl⟩)
  · intro φ
    induction φ with
    | tt => exact Iff.rfl
    | neg _ ih => exact not_congr ih
    | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
    | dia a φ _ =>
      constructor
      · rintro ⟨s, step, body⟩
        match s with
        | .inl _ => exact False.elim step
        | .inr none =>
          exact ⟨.inr (some (ceiling φ)), ⟨step.1, .inr (by simp)⟩, (fresh φ le_rfl).mp body⟩
        | .inr (some k) => exact ⟨.inr (some k), ⟨step.1, .inr (by simp)⟩, body⟩
      · rintro ⟨s, step, body⟩
        cases s with
        | inl => exact False.elim step
        | inr m => exact ⟨.inr m, ⟨step.1, .inl rfl⟩, body⟩

/-- info: 'Issy.Bisimulation.Readout.invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.invariant

/-- info: 'Issy.Bisimulation.Readout.depth_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.depth_le

/-- info: 'Issy.Bisimulation.Readout.separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.separates

/-- info: 'Issy.Bisimulation.Readout.exact_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.exact_separates

/-- info: 'Issy.Bisimulation.Readout.exact_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.exact_depth

/-- info: 'Issy.Bisimulation.Readout.apartAt_iff_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.apartAt_iff_separator

/-- info: 'Issy.Bisimulation.Readout.finite_image_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.finite_image_readout

/-- info: 'Issy.Bisimulation.Readout.coverage_alone_insufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.coverage_alone_insufficient

/-- info: 'Issy.Bisimulation.Readout.infinite_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.infinite_fan

/-- info: 'Issy.Bisimulation.Readout.finite_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.finite_view

/-- info: 'Issy.Bisimulation.Readout.finite_label_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.finite_label_separator

/-- info: 'Issy.Bisimulation.Readout.infinite_alphabet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.infinite_alphabet

end Issy.Bisimulation.Readout

/-- info: 'Issy.Bisimulation.Readout.formula_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Readout.formula_all
