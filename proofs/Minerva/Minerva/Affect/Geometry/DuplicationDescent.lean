import Minerva.Affect.Geometry.VertexDescent

/-!
Coordinate duplication on the two-cube and both projections on its image.
Every named staircase stays observable. The Boolean base is framed by the
inversion parity of the chamber. The dependent payload contains a token and
its one- or two-letter word over the actual Boolean. Each projection supplies
its own chart lift and certificate on the actual intermediate selection.
-/

namespace Minerva.Affect.Geometry.Cube.DuplicationDescent

open VertexDescent

inductive Copy where
  | first
  | second
  deriving DecidableEq

def duplicate : Map 2 3 := ![.axis 0, .axis 0, .axis 1]

def project : Copy → Map 3 2
  | .first => ![.axis 0, .axis 2]
  | .second => ![.axis 1, .axis 2]

def swapCopies : Map 3 3 := ![.axis 1, .axis 0, .axis 2]

theorem coordinate_splits (c : Copy) : duplicate.comp (project c) = Map.id 2 := by
  cases c <;> decide +kernel

theorem swap_geometry :
    duplicate.comp swapCopies = duplicate ∧ swapCopies.comp (project .second) = project .first := by
  decide +kernel

variable {k l : ℕ}

theorem simplex_split (c : Copy) (s : Simplex 2 k) : (s.map duplicate).map (project c) = s := by
  rw [Simplex.map_comp, coordinate_splits, Simplex.map_id]

abbrev order01 : Chamber 2 := Equiv.refl _
abbrev order10 : Chamber 2 := Equiv.swap 0 1
abbrev order012 : Chamber 3 := Equiv.refl _
abbrev order102 : Chamber 3 := Equiv.swap 0 1
abbrev order021 : Chamber 3 := Equiv.swap 1 2

/-- Slot 2 is the unreplicated axis. Its appearance first gives source order
10; each other first slot gives source order 01. -/
def firstOccurrence (q : Chamber 3) : Chamber 2 :=
  if q 0 = 2 then order10 else order01

/-- Exchange the axis names at the outputs of a labelled order. -/
def exchange (q : Chamber 3) : Chamber 3 := q.trans (Equiv.swap 0 1)

/-- The first lift inserts the other copy immediately after the kept copy;
the second lift exchanges the two axis names in that same construction. -/
def lift (c : Copy) (p : Chamber 2) : Chamber 3 :=
  let q := if p 0 = 0 then order012 else (Equiv.swap 0 2).trans (Equiv.swap 0 1)
  match c with
  | .first => q
  | .second => exchange q

theorem firstOccurrence_covers : ∀ (v : Vertex 2) (q : Chamber 3),
    Contains q (duplicate.eval v) → Contains (firstOccurrence q) v := by decide +kernel

theorem lift_covers (c : Copy) : ∀ (v : Vertex 2) (p : Chamber 2),
    Contains p v → Contains (lift c p) (duplicate.eval v) := by
  cases c <;> decide +kernel

theorem firstOccurrence_lift (c : Copy) : ∀ p, firstOccurrence (lift c p) = p := by
  cases c <;> decide +kernel

theorem distinct_lifts : lift .first order01 ≠ lift .second order01 := by decide +kernel

/-- On the two full-image charts, exchanging copies fixes the vertices and
moves the root. No labelled order itself is fixed by this exchange. -/
theorem exchange_chambers :
    exchange order012 = order102 ∧ (∀ q, exchange q ≠ q) ∧
      (∀ q, firstOccurrence (exchange q) = firstOccurrence q) := by decide +kernel

/-- A dependent word stores both the chosen token and its entire spelling. -/
structure Word (b : Bool) where
  token : Bool
  word : List Bool
  spelling : word = List.replicate (if b then 2 else 1) token

def Word.encode (b token : Bool) : Word b := ⟨token, _, rfl⟩

abbrev Pair := (b : Bool) × Word b

def encode (frame seed token : Bool) : Pair := ⟨seed ^^ frame, Word.encode _ token⟩

/-- The new base is determined before reading the token. The output word is
indexed by that Boolean, not by the source base or a fresh choice. -/
def reword (a b : Bool) (mapToken : Bool → Bool) : DependentMap Word Word where
  base x := x ^^ a ^^ b
  fiber _ w := Word.encode _ (mapToken w.token)

def recode (a b : Bool) : DependentMap Word Word := reword a b id

private theorem reword_encode (a b seed token : Bool) (f : Bool → Bool) :
    reword a b f (encode a seed token) = encode b seed (f token) := by
  cases seed <;> cases a <;> cases b <;> rfl

theorem recode_encode (a b seed token : Bool) :
    recode a b (encode a seed token) = encode b seed token := by
  exact reword_encode a b seed token id

theorem recode_comp (a b c : Bool) (x : Pair) :
    recode b c (recode a b x) = recode a c x := by
  rcases x with ⟨v, z⟩
  cases v <;> cases a <;> cases b <;> cases c <;> rfl

theorem recode_self (a : Bool) (x : Pair) : recode a a x = x := by
  rcases x with ⟨v, t, w, rfl⟩
  cases v <;> cases a <;> rfl

/-- Directed adjacent swaps of neighbouring positions in a named order. -/
def Adjacent {n : ℕ} (p q : Chamber n) : Prop :=
  ∃ i j : Fin n, j.val = i.val + 1 ∧ q = (Equiv.swap i j).trans p

instance instDecidableAdjacent {n : ℕ} (p q : Chamber n) : Decidable (Adjacent p q) :=
  inferInstanceAs (Decidable (∃ i j : Fin n, j.val = i.val + 1 ∧ q = (Equiv.swap i j).trans p))

def system {n : ℕ} (g : Chamber n → Bool) : System n where
  Base _ := Bool
  Fiber _ := Word
  Edge p q := PLift (Adjacent p q)
  cross {p q} _ := recode (g p) (g q)

def parity2 (p : Chamber 2) : Bool := decide (p 1 < p 0)

def parity3 (p : Chamber 3) : Bool :=
  decide (p 1 < p 0) ^^ decide (p 2 < p 0) ^^ decide (p 2 < p 1)

abbrev sourceSystem := system parity2
abbrev middleSystem := system parity3

def root {n : ℕ} (g : Chamber n → Bool) (p : Chamber n) (seed token : Bool) : Root (system g) :=
  ⟨p, encode (g p) seed token⟩

abbrev sourceRoot := root parity2 order01
abbrev middleRoot := root parity3 order012

def selected {n : ℕ} (g : Chamber n → Bool) (s : Simplex n k) (r : Chamber n)
    (seed token : Bool) (hr : ∀ i, Contains r (s i)) : Selected (system g) s (root g r seed token) where
  rootContains := hr
  value _ p _ := encode (g p) seed token
  overlap _ _ _ _ _ := rfl
  edge _ p q _ _ _ := recode_encode (g p) (g q) seed token
  anchored _ := rfl

variable {s : Simplex 2 k} {seed token : Bool}

/-- Total coverage includes every target chart at each individual image
vertex. In particular the scheme applies to arbitrary simplices at this root. -/
def duplicationScheme (s : Simplex 2 k) (hs : ∀ i, Contains order01 (s i)) (seed token : Bool) :
    Scheme sourceSystem middleSystem duplicate s (s.map duplicate)
      (sourceRoot seed token) (middleRoot seed token) where
  geometry := rfl
  chart := firstOccurrence
  cover i q := firstOccurrence_covers (s i) q
  transfer q := recode (parity2 (firstOccurrence q)) (parity3 q)
  rootContains i := lift_covers .first (s i) order01 (hs i)
  rootMap := recode (parity2 order01) (parity3 order012)
  rootImage := recode_encode _ _ _ _

private theorem different_adjacent : ∀ p q : Chamber 2, p ≠ q → Adjacent p q := by decide +kernel

private def sourceCrossing (p q : Chamber 2) : Crossing sourceSystem p q :=
  if eq : p = q then eq ▸ Crossing.stay p else .edge ⟨different_adjacent p q eq⟩

private theorem sourceCrossing_apply (p q : Chamber 2) (x : Pair) :
    (sourceCrossing p q).apply x = recode (parity2 p) (parity2 q) x := by
  by_cases eq : p = q
  · subst q
    simp only [sourceCrossing, Crossing.apply]
    exact (recode_self _ x).symm
  · simp [sourceCrossing, eq, Crossing.apply, sourceSystem, system]

/-- Uniform generator squares produce the duplication step on the supplied
selection. No canonical section is substituted for its input. -/
def duplicateStep (Z : Selected sourceSystem s (sourceRoot seed token)) :
    Step duplicate (s.map duplicate) (middleRoot seed token) Z where
  witness := duplicationScheme s Z.rootContains seed token
  checked := by
    refine Scheme.admits_of_squares _ (fun {p q} _ => sourceCrossing (firstOccurrence p) (firstOccurrence q))
      ?_ (by rfl) (fun _ => rfl) Z
    intro p q e x
    change Pair at x
    change recode (parity3 p) (parity3 q) (recode (parity2 (firstOccurrence p)) (parity3 p) x) =
      recode (parity2 (firstOccurrence q)) (parity3 q)
        ((sourceCrossing (firstOccurrence p) (firstOccurrence q)).apply x)
    exact (recode_comp _ _ _ x).trans ((recode_comp _ _ _ x).symm.trans
      (congrArg (fun y : Pair => recode (parity2 (firstOccurrence q)) (parity3 q) y)
        (sourceCrossing_apply _ _ x).symm))

/-- The second projection looks up chart 102 at the returned root 01. Its
global root witness still starts at the retained middle root 012. -/
def projectionScheme (c : Copy) (s : Simplex 2 k) (hs : ∀ i, Contains order01 (s i))
    (seed token : Bool) :
    Scheme middleSystem sourceSystem (project c) (s.map duplicate) s
      (middleRoot seed token) (sourceRoot seed token) where
  geometry := simplex_split c s
  chart := lift c
  cover i p := lift_covers c (s i) p
  transfer p := recode (parity3 (lift c p)) (parity2 p)
  rootContains := hs
  rootMap := recode (parity3 order012) (parity2 order01)
  rootImage := recode_encode _ _ _ _

theorem split_payload (c : Copy) (p : Chamber 2) (x : Pair) :
    recode (parity3 (lift c p)) (parity2 p)
      (recode (parity2 (firstOccurrence (lift c p))) (parity3 (lift c p)) x) = x := by
  rw [recode_comp, firstOccurrence_lift, recode_self]

private theorem value_at_equal {p q : Chamber 2} (eq : p = q)
    (Z : Selected sourceSystem s (sourceRoot seed token)) (i : Fin (k + 1)) hp hq :
    Z.value i p hp = Z.value i q hq := by cases eq; rfl

theorem projection_candidate (c : Copy) (Z : Selected sourceSystem s (sourceRoot seed token))
    (i : Fin (k + 1)) (p : Chamber 2) (hp : Contains p (s i)) :
    (projectionScheme c s Z.rootContains seed token).candidate (duplicateStep Z).target i p hp =
      Z.value i p hp :=
  (split_payload c p _).trans (value_at_equal (firstOccurrence_lift c p) Z i _ hp)

/-- Both checks consume the actual output of duplication. The per-chamber
split proves every target edge and the independent anchored root equation. -/
def projectStep (c : Copy) (Z : Selected sourceSystem s (sourceRoot seed token)) :
    Step (project c) s (sourceRoot seed token) (duplicateStep Z).target where
  witness := projectionScheme c s Z.rootContains seed token
  checked := {
    edge := fun i p q e hp hq =>
      (congrArg (sourceSystem.cross e) (projection_candidate c Z i p hp)).trans
        ((Z.edge i p q e hp hq).trans (projection_candidate c Z i q hq).symm)
    anchored := fun i => (projection_candidate c Z i order01 (Z.rootContains i)).trans
      ((Z.anchored i).trans (projectionScheme c s Z.rootContains seed token).rootImage.symm) }

def trace (c : Copy) (Z : Selected sourceSystem s (sourceRoot seed token)) :
    TwoStep duplicate (project c) (s.map duplicate) s (middleRoot seed token)
      (sourceRoot seed token) Z := ⟨duplicateStep Z, projectStep c Z⟩

/-- Equality of the full original rooted selection after keeping either copy;
every labelled dependent pair, including its spelling, is observed. The two
certificates and their intermediate family remain in the trace. -/
theorem both_return (Z : Selected sourceSystem s (sourceRoot seed token)) :
    (trace .first Z).second.target = Z ∧ (trace .second Z).second.target = Z :=
  ⟨Selected.ext (projection_candidate .first Z), Selected.ext (projection_candidate .second Z)⟩

theorem duplicate_reindex (Z : Selected sourceSystem s (sourceRoot seed token))
    (α : Fin (l + 1) →o Fin (k + 1)) : duplicateStep (Z.reindex α) = (duplicateStep Z).reindex α := rfl

theorem project_reindex (c : Copy) (Z : Selected sourceSystem s (sourceRoot seed token))
    (α : Fin (l + 1) →o Fin (k + 1)) : projectStep c (Z.reindex α) = (projectStep c Z).reindex α := rfl

/-- Each independently built restricted trace uses the original chart and
fibre map at every surviving occurrence (including faces and degeneracies). -/
theorem trace_reindex (c : Copy) (Z : Selected sourceSystem s (sourceRoot seed token))
    (α : Fin (l + 1) →o Fin (k + 1)) : trace c (Z.reindex α) = (trace c Z).reindex α := rfl

abbrev chain := staircase order01

def input (seed token : Bool) : Selected sourceSystem chain (sourceRoot seed token) :=
  selected parity2 chain order01 seed token fun i => ⟨i, rfl⟩

abbrev omitFirst : Fin 2 →o Fin 3 := (Fin.succAboveOrderEmb 0).toOrderHom
abbrev repeatFirst : Fin 4 →o Fin 3 := Fin.predAboveOrderHom 0

theorem face_and_degeneracy (c : Copy) (seed token : Bool) :
    omitFirst 0 = 1 ∧ repeatFirst 0 = 0 ∧ repeatFirst 1 = 0 ∧
    trace c ((input seed token).reindex omitFirst) = (trace c (input seed token)).reindex omitFirst ∧
    trace c ((input seed token).reindex repeatFirst) = (trace c (input seed token)).reindex repeatFirst :=
  ⟨rfl, rfl, rfl, trace_reindex _ _ _, trace_reindex _ _ _⟩

abbrev topPoint : Fin 1 →o Fin 3 := OrderHom.const _ 2

private theorem topContains021 : Contains order021 ((chain.map duplicate) 2) := by decide +kernel

/-- The retained view carries the original source as well as the top-point
restriction. The newly visible 021 word is the original top vertex's word. -/
theorem top_point_restriction (c : Copy) (token : Bool) :
    let Z := input false token
    let R : TwoStep.Restriction duplicate (project c) (chain.map duplicate) chain
        (middleRoot false token) (sourceRoot false token) Z 0 := ⟨trace c Z, topPoint⟩
    R.original.first.source = Z ∧ R.localTrace.second.target = Z.reindex topPoint ∧
      R.localTrace.first.target.value 0 order021 topContains021 =
        R.original.first.target.value 2 order021 (by decide) ∧
      (R.localTrace.first.target.value 0 order021 topContains021).2.word = [token, token] := by
  dsimp only
  refine ⟨rfl, ?_, rfl, rfl⟩
  have returned : (trace c (input false token)).second.target = input false token :=
    Selected.ext (projection_candidate c (input false token))
  exact congrArg (fun Y => Y.reindex topPoint) returned

/-- The interior restricts the full image to two labelled chambers. The
last-vertex face drops that restriction, and exposes the edge 012 → 021. -/
theorem image_and_top_face :
    (∀ q, (∀ i, Contains q ((chain.map duplicate) i)) ↔ q = order012 ∨ q = order102) ∧
    (∀ q, Contains q ((chain.map duplicate) 2)) ∧
    ¬ (∀ i, Contains order021 ((chain.map duplicate) i)) ∧ Adjacent order012 order021 := by
  decide +kernel

/-- A locally typed false-base word at 021 disagrees with the new top-face
edge from 012. The valid section supplies the true-base two-letter word. -/
theorem top_edge_rejects_wrong_word (token : Bool) :
    ∃ e : middleSystem.Edge order012 order021,
      middleSystem.cross e ⟨false, Word.encode false token⟩ =
        ((duplicateStep (input false token)).target.reindex topPoint).value 0 order021 (by decide) ∧
      middleSystem.cross e ⟨false, Word.encode false token⟩ ≠ ⟨false, Word.encode false token⟩ := by
  refine ⟨⟨image_and_top_face.2.2.2⟩, rfl, ?_⟩
  intro same
  have impossible : true = false := congrArg (fun x : Pair => x.1) same
  cases impossible

theorem labelled_values (token : Bool) :
    ((input false token).value 0 order01 (by decide)).2.word = [token] ∧
    ((input false token).value 0 order10 (by decide)).2.word = [token, token] ∧
    ((duplicateStep (input false token)).target.value 2 order012 (by decide)).1 = false ∧
    ((duplicateStep (input false token)).target.value 2 order102 (by decide)).1 = true ∧
    ((duplicateStep (input false token)).target.value 2 order021 (by decide)).2.word = [token, token] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Equal base families can carry distinguishable selected words. -/
theorem same_base_distinct_tokens (i : Fin 3) (p : Chamber 2) (hp : Contains p (chain i)) :
    ((input false false).value i p hp).1 = ((input false true).value i p hp).1 ∧
    ((input false false).value i p hp).2.token ≠ ((input false true).value i p hp).2.token :=
  ⟨rfl, by change false ≠ true; decide⟩

/-- A value constant on each copy-exchange orbit already fails on the
duplicated root orbit, even if its observer only requests the Boolean base. -/
theorem no_copy_invariant_readout (token : Bool) :
    ¬ ∃ f : Chamber 3 → Bool, (∀ p, f (exchange p) = f p) ∧
      ∀ p (hp : Contains p ((chain.map duplicate) 2)),
        f p = ((duplicateStep (input false token)).target.value 2 p hp).1 := by
  rintro ⟨f, invariant, reads⟩
  have impossible : true = false :=
    (reads (exchange order012) (by decide)).symm.trans
      ((invariant order012).trans (reads order012 (by decide)))
  cases impossible

private theorem exchange_cover : ∀ (v : Vertex 3) (q : Chamber 3),
    Contains q (swapCopies.eval v) → Contains (exchange q) v := by decide +kernel

private theorem exchange_root_cover : ∀ v : Vertex 3,
    Contains order012 v → Contains order102 (swapCopies.eval v) := by decide +kernel

private theorem exchange_adjacent : ∀ p q : Chamber 3,
    Adjacent p q → Adjacent (exchange p) (exchange q) := by decide +kernel

private theorem cast_pair {n : ℕ} (g : Chamber n → Bool) {p q : Chamber n}
    (h : p = q) (x : Pair) : (h ▸ (x : (system g).Value p) : (system g).Value q) = x := by
  cases h
  rfl

/-- The swap acts on every labelled incidence and its edge. Its root is the
transported root 102, with the dependent value over its changed Boolean. -/
def exchangeStep {t : Simplex 3 k} (Y : Selected middleSystem t (middleRoot seed token)) :
    Step swapCopies (t.map swapCopies) (root parity3 order102 seed token) Y := by
  let H : Scheme middleSystem middleSystem swapCopies t (t.map swapCopies)
      (middleRoot seed token) (root parity3 order102 seed token) := {
    geometry := rfl
    chart := exchange
    cover := fun i q => exchange_cover (t i) q
    transfer := fun q => recode (parity3 (exchange q)) (parity3 q)
    rootContains := fun i => exchange_root_cover (t i) (Y.rootContains i)
    rootMap := recode (parity3 order012) (parity3 order102)
    rootImage := recode_encode _ _ _ _ }
  have rootChart : exchange order102 = order012 := by decide +kernel
  refine ⟨H, H.admits_of_squares (fun {p q} e => .edge ⟨exchange_adjacent p q e.down⟩) ?_ rootChart ?_ Y⟩
  · intro p q e x
    change Pair at x
    exact (recode_comp _ _ _ x).trans (recode_comp _ _ _ x).symm
  · intro x
    change Pair at x
    change recode (parity3 (exchange order102)) (parity3 order102) x =
      recode (parity3 order012) (parity3 order102)
        (rootChart ▸ (x : middleSystem.Value (exchange order102)) : middleSystem.Value order012)
    exact (congrArg (fun p => recode (parity3 p) (parity3 order102) x) rootChart).trans
      (congrArg (fun y : Pair => recode (parity3 order012) (parity3 order102) y)
        (cast_pair parity3 rootChart x).symm)

theorem swap_moves_root (token : Bool) :
    (chain.map duplicate).map swapCopies = chain.map duplicate ∧
    exchange order012 = order102 ∧ order012 ≠ order102 ∧
    (middleRoot false token).value = ⟨false, Word.encode false token⟩ ∧
    (exchangeStep (duplicateStep (input false token)).target).witness.rootMap
      (middleRoot false token).value = ⟨true, Word.encode true token⟩ :=
  ⟨(Simplex.map_comp _ _ _).trans (congrArg (chain.map ·) swap_geometry.1),
    exchange_chambers.1, by decide, rfl, rfl⟩

/-- The swapped selection assigns the same value at each *same* labelled
chart on the image, while its distinguished root has moved to 102. -/
theorem swap_duplicate_value (Z : Selected sourceSystem s (sourceRoot seed token))
    (i : Fin (k + 1)) (q : Chamber 3) (hp : Contains q (((s.map duplicate).map swapCopies) i))
    (hq : Contains q ((s.map duplicate) i)) :
    (exchangeStep (duplicateStep Z).target).target.value i q hp =
      (duplicateStep Z).target.value i q hq := by
  have heq := exchange_chambers.2.2 q
  have valueEq := value_at_equal heq Z i
    (firstOccurrence_covers _ _ (exchange_cover _ _ hp)) (firstOccurrence_covers _ _ hq)
  exact (recode_comp _ _ _ _).trans
    ((congrArg (fun x : Pair => recode (parity2 (firstOccurrence (exchange q))) (parity3 q) x) valueEq).trans
      (congrArg (fun p => recode (parity2 p) (parity3 q)
        (Z.value i (firstOccurrence q) (firstOccurrence_covers _ _ hq))) heq))

/-! Independence control. Only the directed adjacent edge 10 → 01 is
declared in the source. It preserves the framed base and resets the token to
false. Both certificates below satisfy that same edge and original root. -/

private def oneWay : System 2 where
  Base _ := Bool
  Fiber _ := Word
  Edge p q := PLift (p = order10 ∧ q = order01)
  cross {p q} _ := reword (parity2 p) (parity2 q) (fun _ => false)

private def oneWayRoot : Root oneWay := ⟨order01, encode (parity2 order01) false false⟩

private def oneWayInput : Selected oneWay chain oneWayRoot where
  rootContains i := ⟨i, rfl⟩
  value _ p _ := encode (parity2 p) false false
  overlap _ _ _ _ _ := rfl
  edge _ p q _ _ _ := reword_encode (parity2 p) (parity2 q) false false (fun _ => false)
  anchored _ := rfl

private def oneWayDuplicate : Step duplicate (chain.map duplicate) (middleRoot false false) oneWayInput where
  witness := {
    geometry := rfl
    chart := firstOccurrence
    cover := fun i q => firstOccurrence_covers (chain i) q
    transfer := fun q => recode (parity2 (firstOccurrence q)) (parity3 q)
    rootContains := (duplicateStep (input false false)).witness.rootContains
    rootMap := recode (parity2 order01) (parity3 order012)
    rootImage := rfl }
  checked := {
    edge := (duplicateStep (input false false)).checked.edge
    anchored := (duplicateStep (input false false)).checked.anchored }

private def returnedToken (c : Copy) (p : Chamber 2) (b : Bool) : Bool :=
  if c = .second ∧ p = order10 then !b else b

private def oneWayReturn (c : Copy) :
    Scheme middleSystem oneWay (project c) (chain.map duplicate) chain (middleRoot false false) oneWayRoot where
  geometry := simplex_split c chain
  chart := lift c
  cover i p := lift_covers c (chain i) p
  transfer p := reword (parity3 (lift c p)) (parity2 p) (returnedToken c p)
  rootContains := oneWayInput.rootContains
  rootMap := recode (parity3 order012) (parity2 order01)
  rootImage := rfl

private theorem oneWayCandidate (c : Copy) (i : Fin 3) (p : Chamber 2) (hp : Contains p (chain i)) :
    (oneWayReturn c).candidate oneWayDuplicate.target i p hp =
      encode (parity2 p) false (returnedToken c p false) := by
  change reword (parity3 (lift c p)) (parity2 p) (returnedToken c p)
    (recode (parity2 (firstOccurrence (lift c p))) (parity3 (lift c p))
      (encode (parity2 (firstOccurrence (lift c p))) false false)) = _
  rw [recode_encode, reword_encode]

private def oneWayProjection (c : Copy) : Step (project c) chain oneWayRoot oneWayDuplicate.target where
  witness := oneWayReturn c
  checked := {
    edge := by
      intro i p q e hp hq
      change reword (parity2 p) (parity2 q) (fun _ => false)
        ((oneWayReturn c).candidate oneWayDuplicate.target i p hp) = _
      rw [oneWayCandidate, oneWayCandidate, reword_encode]
      obtain ⟨_, rfl⟩ := e.down
      cases c <;> rfl
    anchored := fun i => (oneWayCandidate c i order01 (oneWayInput.rootContains i)).trans (by cases c <;> rfl) }

/-- Both projections have identity coordinate composite. Both returns satisfy
the same original anchor and all declared edges on the same actual middle.
The second changes the token at chamber 10 while preserving the entire base
family. Thus the first fibre split cannot certify the second. -/
theorem one_return_does_not_force_the_other :
    duplicate.comp (project .first) = Map.id 2 ∧ duplicate.comp (project .second) = Map.id 2 ∧
    ∃ (C : System.{0,0,0} 2) (r : Root C) (Z : Selected C chain r)
      (H : Step duplicate (chain.map duplicate) (middleRoot false false) Z)
      (L : Step (project .first) chain r H.target) (R : Step (project .second) chain r H.target),
      L.target = Z ∧ R.target ≠ Z ∧ ∀ i p hp, (R.target.value i p hp).1 = (Z.value i p hp).1 := by
  refine ⟨coordinate_splits _, coordinate_splits _, oneWay, oneWayRoot, oneWayInput,
    oneWayDuplicate, oneWayProjection .first, oneWayProjection .second, ?_, ?_, ?_⟩
  · exact Selected.ext (fun i p hp => (oneWayCandidate .first i p hp).trans (by rfl))
  · intro same
    have impossible : true = false :=
      congrArg (fun Y : Selected oneWay chain oneWayRoot => (Y.value 0 order10 (by decide)).2.token) same
    cases impossible
  · intro i p hp
    have sameBase := congrArg (fun x : Pair => x.1) (oneWayCandidate .second i p hp)
    exact sameBase

end Minerva.Affect.Geometry.Cube.DuplicationDescent

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.Copy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.Copy

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicate

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.project

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.swapCopies' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.swapCopies

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.coordinate_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.coordinate_splits

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_geometry

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.simplex_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.simplex_split

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.order01' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.order01

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.order10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.order10

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.order012' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.order012

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.order102' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.order102

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.order021' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.order021

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.exchange

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.lift

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence_covers

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.lift_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.lift_covers

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.firstOccurrence_lift

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.distinct_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.distinct_lifts

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.exchange_chambers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.exchange_chambers

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.Word' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.Word

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.Word.encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.Word.encode

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.Pair' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.Pair

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.encode

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.reword' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.reword

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.recode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.recode

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_encode

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_comp

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_self' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.recode_self

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.Adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.Adjacent

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.instDecidableAdjacent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.instDecidableAdjacent

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.system' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.system

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.parity2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.parity2

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.parity3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.parity3

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.sourceSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.sourceSystem

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.middleSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.middleSystem

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.root

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.sourceRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.sourceRoot

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.middleRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.middleRoot

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.selected

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicationScheme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicationScheme

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicateStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicateStep

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.projectionScheme' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.projectionScheme

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.split_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.split_payload

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.projection_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.projection_candidate

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.projectStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.projectStep

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.trace

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.both_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.both_return

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicate_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.duplicate_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.project_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.project_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.trace_reindex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.trace_reindex

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.chain

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.input

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.omitFirst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.omitFirst

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.repeatFirst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.repeatFirst

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.face_and_degeneracy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.face_and_degeneracy

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.topPoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.topPoint

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.top_point_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.top_point_restriction

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.image_and_top_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.image_and_top_face

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.top_edge_rejects_wrong_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.top_edge_rejects_wrong_word

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.labelled_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.labelled_values

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.same_base_distinct_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.same_base_distinct_tokens

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.no_copy_invariant_readout' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.no_copy_invariant_readout

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.exchangeStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.exchangeStep

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_moves_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_moves_root

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_duplicate_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.swap_duplicate_value

/-- info: 'Minerva.Affect.Geometry.Cube.DuplicationDescent.one_return_does_not_force_the_other' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Cube.DuplicationDescent.one_return_does_not_force_the_other
