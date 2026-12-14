import Minerva.Experiments.RunKoszul.PrescribedUnitLoss
import Minerva.Experiments.RunKoszul.PrefixReachabilityTargets

/-!
# Feasibility controls for prescribed unit-shift losses

The declaration tables give admitted six-state histories in which
feasible contexts for the prescribed pair can fail union closure or have a
gap between comparable contexts. The contexts and obstructions refer to
actual cuts of the seed and its terminal erasure.
-/

namespace Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples

open EndingCells EndingCells.LiveHiding EndingCells.PrefixReachability
open scoped BigOperators

abbrev State := ZMod 6

section DeclarationTables

variable {Event : Type}

/-- Each row lists the unordered pairs declared at that residue. -/
private def automatonOfRows [DecidableEq Event]
    (weight : Event → State) (row : State → List (Event × Event)) :
    Automaton State Event where
  step state event := some (state + weight event)
  declared state left right :=
    left ≠ right ∧ ((left, right) ∈ row state ∨ (right, left) ∈ row state)
  symmetric h := ⟨h.1.symm, h.2.symm⟩
  irreflexive _ _ h := h.1 rfl
  square := by
    intro state left right _
    refine ⟨state + weight left + weight right, rfl, ?_⟩
    change some (state + weight right + weight left) = some (state + weight left + weight right)
    rw [add_right_comm state (weight right) (weight left)]

private def decidableDeclaration [DecidableEq Event] (weight : Event → State)
    (row : State → List (Event × Event)) (state : State) (left right : Event) :
    Decidable ((automatonOfRows weight row).declared state left right) :=
  inferInstanceAs (Decidable
    (left ≠ right ∧ ((left, right) ∈ row state ∨ (right, left) ∈ row state)))

private def inverseFaces (A : Automaton State Event) (weight : Event → State)
    (state : State) (left middle right : Event) : Prop :=
  A.declared state left right ∧
    A.declared (state + weight left) middle right ∧
    A.declared (state + weight right) left middle →
  A.declared state left middle ∧
    A.declared state middle right ∧
    A.declared (state + weight middle) left right

private instance (A : Automaton State Event) [∀ state a b, Decidable (A.declared state a b)]
    (weight : Event → State) (state : State) (left middle right : Event) :
    Decidable (inverseFaces A weight state left middle right) := by
  unfold inverseFaces
  infer_instance

/-- Translations fix the intermediate states in the inverse cube test. -/
private theorem inverseCubeAt_of_faces {A : Automaton State Event} {weight : Event → State}
    (translation : ActsByTranslations A weight)
    (checks : ∀ state left middle right, inverseFaces A weight state left middle right)
    (state : State) : InverseCubeAt A state := by
  intro left middle right upper
  obtain ⟨outer, ⟨afterLeft, stepLeft, faceLeft⟩, ⟨afterRight, stepRight, faceRight⟩⟩ := upper
  have eqLeft := Option.some.inj ((translation state left).symm.trans stepLeft)
  have eqRight := Option.some.inj ((translation state right).symm.trans stepRight)
  obtain ⟨baseLeft, baseRight, shifted⟩ :=
    checks state left middle right ⟨outer, eqLeft.symm ▸ faceLeft, eqRight.symm ▸ faceRight⟩
  exact ⟨baseLeft, baseRight, state + weight middle, translation state middle, shifted⟩

private theorem allStatesReachable {A : Automaton State Event} {source : State}
    {weight : Event → State} (translation : ActsByTranslations A weight)
    {unit : Event} (one : weight unit = 1) (state : State) :
    ∃ run : Run A source, run.target = state := by
  let word := List.replicate (state - source).val unit
  refine ⟨⟨word, source + (word.map weight).sum, execute_of_translations translation source word⟩, ?_⟩
  change source + ((List.replicate (state - source).val unit).map weight).sum = state
  rw [List.map_replicate, List.sum_replicate, one, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
    add_comm source, sub_add_cancel]

end DeclarationTables

private theorem minimal_loss_of_zero_state_iff {Event : Type} [DecidableEq Event]
    {A : Automaton State Event} {source : State} {weight : Event → State}
    [∀ state a b, Decidable (A.declared state a b)]
    {total residual : RunClass A source} {e a b : Event} {K : Finset Event}
    (translation : ActsByTranslations A weight) (inverse : InverseCube A source)
    (distinct : Distinct total) (terminal : Snoc residual e total)
    (unit : weight e = 1) (mask : ∀ state, A.declared state a b ↔ state ≠ 1)
    (feasible : FeasibleContext total residual e K a b)
    (zero_state : ∀ ⦃J⦄, J ⊆ K → (source + (∑ event ∈ J, weight event) = 0 ↔ J = K)) :
    ∃ raised, SquareContext total residual e K a b raised ∧ ¬ A.declared raised.target a b ∧
      ∀ ⦃J localRaised⦄, J ⊂ K → SquareContext total residual e J a b localRaised →
        A.declared localRaised.target a b := by
  have loses {J localRaised} (context : SquareContext total residual e J a b localRaised)
      (included : J ⊆ K) : (¬ A.declared localRaised.target a b) ↔ J = K :=
    (context.unit_loss_iff_sum_eq_zero translation inverse distinct terminal unit mask).trans
      (zero_state included)
  obtain ⟨raised, context⟩ := feasible
  refine ⟨raised, context, (loses context Finset.Subset.rfl).mpr rfl, ?_⟩
  intro J localRaised smaller other
  have ⟨inside, ne⟩ := Finset.ssubset_iff_subset_ne.mp smaller
  exact Decidable.byContradiction fun lost => ne ((loses other inside).mp lost)

section CutChecks

variable {State Event : Type} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}
variable [∀ state a b, Decidable (A.declared state a b)]

private theorem cut_of_trace {seed : Run A source} {K : Finset Event} (trace : List Nat)
    (checked : checkTrace seed (distinctPrefixTest K) trace = true) :
    IsCut (RunClass.ofRun seed) K :=
  (hasTarget_distinctPrefix_iff seed K).mp (checkTrace_sound checked)

/-- With one outsider, an actual cut would end a representative in that
outsider. A failed terminal sweep excludes all such representatives. -/
private theorem no_cut_of_blocked_sweep {seed base : Run A source} {outsider : Event}
    {suffix : List Event} {K : Finset Event} (inverse : InverseCube A source)
    (distinct : Distinct (RunClass.ofRun seed)) (fresh : outsider ∉ K)
    (names : occurrences (RunClass.ofRun seed) = insert outsider K)
    (split : seed.word = base.word ++ outsider :: suffix) (rightmost : outsider ∉ suffix)
    (blocked : terminalSweep A outsider base.target suffix = none) :
    ¬ IsCut (RunClass.ofRun seed) K := by
  intro cut
  have step : Append (RunClass.ofRun seed) outsider K (occurrences (RunClass.ofRun seed)) :=
    ⟨cut, (Prefix.refl _).isCut distinct, fresh, names⟩
  obtain ⟨_, after, _, afterPrefix, _, afterNames, ending⟩ := step.snoc inverse distinct
  have same := Prefix.eq_of_occurrences inverse distinct afterPrefix (Prefix.refl _) afterNames
  have completed := terminalSweep_complete inverse split rightmost (same ▸ ending)
  rw [blocked] at completed
  contradiction

omit [DecidableEq Event] in
private theorem snoc_of_sweep {seed base head : Run A source} {event : Event} {suffix : List Event}
    (split : seed.word = base.word ++ event :: suffix) (headWord : head.word = base.word ++ suffix)
    (success : terminalSweep A event base.target suffix = some head.target) :
    Snoc (RunClass.ofRun head) event (RunClass.ofRun seed) := by
  obtain ⟨witness, word, _, ending⟩ := terminalSweep_sound split success
  exact (Run.eq_of_word (word.trans headWord.symm)) ▸ ending

end CutChecks

namespace Nonunion

abbrev Event := Fin 6

def x : Event := 0
def y : Event := 1
def z : Event := 2
def b : Event := 3
def a : Event := 4
def e : Event := 5

def weight (event : Event) : State :=
  if event = b then 0 else if event = z then 2 else 1

private def row (state : State) : List (Event × Event) :=
  [(y, b), (z, b)] ++
    (if state ≠ 1 then [(x, b), (x, a), (x, e), (a, b), (b, e), (a, e)] else []) ++
    (if state.val ∈ [2, 3, 4] then [(x, y), (x, z), (y, a), (y, e), (z, a)] else []) ++
    (if state.val ∈ [0, 2, 3, 5] then [(y, z)] else []) ++
    (if state.val ∈ [0, 2, 3, 4] then [(z, e)] else [])

def automaton : Automaton State Event := automatonOfRows weight row

instance declarationDecision (state : State) (left right : Event) :
    Decidable (automaton.declared state left right) :=
  decidableDeclaration weight row state left right

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

theorem hidden_weight : weight e = 1 := by decide

theorem prescribed_mask : ∀ state : State, automaton.declared state a b ↔ state ≠ 1 := by decide

/-- Check all six residues and all ordered triples of raw labels. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state :=
  inverseCubeAt_of_faces translation (by decide) state

theorem inverse : InverseCube automaton 2 := fun run => inverse_at run.target

theorem all_states_reachable (state : State) : ∃ run : Run automaton 2, run.target = state :=
  allStatesReachable translation hidden_weight state

private def runOf (word : List Event) : Run automaton 2 :=
  ⟨word, 2 + (word.map weight).sum, execute_of_translations translation 2 word⟩

private def residualSeed : Run automaton 2 := runOf [x, y, z, b, a]
private def seed : Run automaton 2 := runOf (residualSeed.word ++ [e])

def residual : RunClass automaton 2 := RunClass.ofRun residualSeed
def total : RunClass automaton 2 := RunClass.ofRun seed

theorem terminal : Snoc residual e total := Snoc.of_word residualSeed seed rfl

theorem distinct : Distinct total := distinct_of_word (run := seed) (by decide)

def reference : Finset Event := {x, y, z}

private theorem reference_square : ActualSquare residual reference a b where
  distinct := by decide
  leftFresh := by decide
  rightFresh := by decide
  base := cut_of_trace (seed := residualSeed) [] (by decide)
  left := cut_of_trace (seed := residualSeed) [3] (by decide)
  right := cut_of_trace (seed := residualSeed) [] (by decide)
  top := cut_of_trace (seed := residualSeed) [] (by decide)

private theorem reference_raised : IsCut total (insert e reference) :=
  cut_of_trace (seed := seed) [4, 3] (by decide)

theorem reference_feasible : FeasibleContext total residual e reference a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square Finset.Subset.rfl).mpr
    ⟨⟨Finset.Subset.rfl, reference_square.top⟩, reference_raised⟩

theorem zero_state_iff {K : Finset Event} (included : K ⊆ reference) :
    (2 : State) + (∑ event ∈ K, weight event) = 0 ↔ K = reference := by
  have check : ∀ J ∈ reference.powerset,
      (2 : State) + (∑ event ∈ J, weight event) = 0 ↔ J = reference := by decide
  exact check K (Finset.mem_powerset.mpr included)

/-- The full context is an inclusion-minimal lost square for the prescribed pair. -/
theorem reference_lost :
    ∃ raised, SquareContext total residual e reference a b raised ∧
      ¬ automaton.declared raised.target a b ∧
      ∀ ⦃J localRaised⦄, J ⊂ reference → SquareContext total residual e J a b localRaised →
        automaton.declared localRaised.target a b :=
  minimal_loss_of_zero_state_iff translation inverse distinct terminal hidden_weight prescribed_mask
    reference_feasible (fun _ included => zero_state_iff included)

private theorem x_feasible : FeasibleContext total residual e {x} a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square (by decide)).mpr
    ⟨⟨by decide, cut_of_trace (seed := residualSeed) [2, 1, 3, 2] (by decide)⟩,
      cut_of_trace (seed := seed) [4, 3, 2, 1] (by decide)⟩

private theorem z_feasible : FeasibleContext total residual e {z} a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square (by decide)).mpr
    ⟨⟨by decide, cut_of_trace (seed := residualSeed) [0, 1, 0, 2, 1, 3, 2] (by decide)⟩,
      cut_of_trace (seed := seed) [0, 1, 0, 4, 3, 2, 1] (by decide)⟩

-- The omitted y crosses z and b, but cannot cross a at state five.
private theorem missing_union_top : ¬ IsCut residual (insert b (insert a ({x} ∪ {z}))) :=
  no_cut_of_blocked_sweep (base := runOf [x]) (suffix := [z, b, a]) inverse
    (distinct_of_snoc distinct terminal) (by decide) (by decide) rfl (by decide) (by decide)

/-- Two feasible singletons below the minimal prescribed loss have an
infeasible ordinary union strictly below that loss. -/
theorem singleton_union_failure :
    ({x} ∪ {z} : Finset Event) ⊂ reference ∧
      FeasibleContext total residual e {x} a b ∧
      FeasibleContext total residual e {z} a b ∧
      ¬ FeasibleContext total residual e ({x} ∪ {z}) a b := by
  refine ⟨by decide, x_feasible, z_feasible, ?_⟩
  rintro ⟨_, context⟩
  exact missing_union_top context.square.top

-- Removing b would require crossing a and then e at the missing residue one.
private theorem missing_raised_left : ¬ IsCut total (insert e (insert a reference)) :=
  no_cut_of_blocked_sweep (base := runOf [x, y, z]) (suffix := [a, e]) inverse distinct
    (by decide) (by decide) rfl (by decide) (by decide)

theorem pair_left_obstruction : EdgeObstruction total residual e reference a :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, reference_square.leftFresh, rfl⟩,
    reference_raised, missing_raised_left⟩

end Nonunion

namespace HiddenGap

abbrev Event := Fin 5

def x : Event := 0
def y : Event := 1
def b : Event := 2
def a : Event := 3
def e : Event := 4

def weight (event : Event) : State := if event = b then 0 else 1

private def row (state : State) : List (Event × Event) :=
  [(b, x), (b, y)] ++
    match state.val with
    | 0 => [(a, b), (a, e), (b, e)]
    | 1 => []
    | 2 | 3 => [(a, b)]
    | 4 => [(a, b), (a, y), (b, e), (e, x), (x, y)]
    | 5 => [(a, b), (a, x), (b, e), (e, y)]
    | _ => []

def automaton : Automaton State Event := automatonOfRows weight row

instance declarationDecision (state : State) (left right : Event) :
    Decidable (automaton.declared state left right) :=
  decidableDeclaration weight row state left right

theorem translation : ActsByTranslations automaton weight := fun _ _ => rfl

theorem hidden_weight : weight e = 1 := by decide

theorem prescribed_mask : ∀ state : State, automaton.declared state a b ↔ state ≠ 1 := by decide

/-- Check all six residues and all ordered triples of raw labels. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state :=
  inverseCubeAt_of_faces translation (by decide) state

theorem inverse : InverseCube automaton 4 := fun run => inverse_at run.target

theorem all_states_reachable (state : State) : ∃ run : Run automaton 4, run.target = state :=
  allStatesReachable translation hidden_weight state

private def runOf (word : List Event) : Run automaton 4 :=
  ⟨word, 4 + (word.map weight).sum, execute_of_translations translation 4 word⟩

private def residualSeed : Run automaton 4 := runOf [x, y, b, a]
private def seed : Run automaton 4 := runOf (residualSeed.word ++ [e])

def residual : RunClass automaton 4 := RunClass.ofRun residualSeed
def total : RunClass automaton 4 := RunClass.ofRun seed

theorem terminal : Snoc residual e total := Snoc.of_word residualSeed seed rfl

theorem distinct : Distinct total := distinct_of_word (run := seed) (by decide)

def reference : Finset Event := {x, y}

private theorem reference_square : ActualSquare residual reference a b where
  distinct := by decide
  leftFresh := by decide
  rightFresh := by decide
  base := cut_of_trace (seed := residualSeed) [] (by decide)
  left := cut_of_trace (seed := residualSeed) [2] (by decide)
  right := cut_of_trace (seed := residualSeed) [] (by decide)
  top := cut_of_trace (seed := residualSeed) [] (by decide)

private theorem reference_raised : IsCut total (insert e reference) :=
  cut_of_trace (seed := seed) [3, 2] (by decide)

theorem reference_feasible : FeasibleContext total residual e reference a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square Finset.Subset.rfl).mpr
    ⟨⟨Finset.Subset.rfl, reference_square.top⟩, reference_raised⟩

theorem empty_feasible : FeasibleContext total residual e ∅ a b :=
  (PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square (by decide)).mpr
    ⟨⟨by decide, cut_of_trace (seed := residualSeed) [0, 1, 0, 2, 1] (by decide)⟩,
      cut_of_trace (seed := seed) [3, 2, 1, 0] (by decide)⟩

-- The omitted y crosses b but cannot cross a at state five.
private theorem missing_x_top : ¬ IsCut residual (insert b (insert a {x})) :=
  no_cut_of_blocked_sweep (base := runOf [x]) (suffix := [b, a]) inverse
    (distinct_of_snoc distinct terminal) (by decide) (by decide) rfl (by decide) (by decide)

-- Delete the two endable outsiders a and b. In the shorter history the
-- remaining outsider x cannot cross e at state five.
private theorem missing_y_hidden : ¬ IsCut total (insert e {y}) := by
  intro cut
  let beforeA := runOf [x, y, b, e]
  let beforeB := runOf [x, y, e]
  have endA : Snoc (RunClass.ofRun beforeA) a total :=
    snoc_of_sweep (base := runOf [x, y, b]) (suffix := [e]) rfl rfl (by decide)
  have endB : Snoc (RunClass.ofRun beforeB) b (RunClass.ofRun beforeA) :=
    snoc_of_sweep (base := runOf [x, y]) (suffix := [e]) rfl rfl (by decide)
  have beforePrefix : Prefix total (RunClass.ofRun beforeB) :=
    ((Prefix.refl _).of_snoc endB).of_snoc endA
  have localCut := (beforePrefix.cut_iff inverse distinct).mpr
    ⟨cut, by decide⟩
  exact no_cut_of_blocked_sweep (base := runOf []) (suffix := [y, e]) inverse
    (beforePrefix.distinct distinct) (by decide) (by decide) rfl (by decide) (by decide) localCut

/-- The two families have different middle contexts between the common
empty and full contexts. -/
theorem singleton_faces :
    IsCut total (insert e {x}) ∧ ¬ PairFaceEnvelope residual reference a b {x} ∧
      PairFaceEnvelope residual reference a b {y} ∧ ¬ IsCut total (insert e {y}) :=
  ⟨cut_of_trace (seed := seed) [3, 2, 1] (by decide), fun h => missing_x_top h.2,
    ⟨by decide, cut_of_trace (seed := residualSeed) [0, 1, 2] (by decide)⟩, missing_y_hidden⟩

theorem feasible_iff_empty_or_reference {K : Finset Event} (included : K ⊆ reference) :
    FeasibleContext total residual e K a b ↔ K = ∅ ∨ K = reference := by
  constructor
  · intro feasible
    have check : ∀ J ∈ reference.powerset, J = ∅ ∨ J = {x} ∨ J = {y} ∨ J = reference :=
      by decide
    rcases check K (Finset.mem_powerset.mpr included) with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact (singleton_faces.2.1 (feasible.pairFaceEnvelope included)).elim
    · have raised :=
        ((PairFaceEnvelope.feasible_iff inverse distinct terminal reference_square included).mp
          feasible).2
      exact (missing_y_hidden raised).elim
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact empty_feasible
    · exact reference_feasible

/-- The empty and full contexts are feasible, but even a path of set
insertions through feasible contexts is impossible. -/
theorem no_feasible_one_name_path :
    ¬ Relation.ReflTransGen (fun (H J : Finset Event) =>
      ∃ event, event ∉ H ∧ J = insert event H ∧ FeasibleContext total residual e H a b ∧
        FeasibleContext total residual e J a b) ∅ reference := by
  intro path
  have different : reference ≠ (∅ : Finset Event) := by decide
  obtain ⟨prior, _, event, fresh, added, feasible, _⟩ := path.cases_tail.resolve_left different
  have below : prior ⊆ reference := added.symm ▸ Finset.subset_insert event prior
  have card := Finset.card_insert_of_notMem fresh
  rw [← added, show reference.card = 2 by decide] at card
  rcases (feasible_iff_empty_or_reference below).mp feasible with rfl | rfl
  · simp at card
  · rw [show reference.card = 2 by decide] at card
    omega

theorem zero_state_iff {K : Finset Event} (included : K ⊆ reference) :
    (4 : State) + (∑ event ∈ K, weight event) = 0 ↔ K = reference := by
  have check : ∀ J ∈ reference.powerset,
      (4 : State) + (∑ event ∈ J, weight event) = 0 ↔ J = reference := by decide
  exact check K (Finset.mem_powerset.mpr included)

/-- The full context is an inclusion-minimal lost square for the prescribed pair. -/
theorem reference_lost :
    ∃ raised, SquareContext total residual e reference a b raised ∧
      ¬ automaton.declared raised.target a b ∧
      ∀ ⦃J localRaised⦄, J ⊂ reference → SquareContext total residual e J a b localRaised →
        automaton.declared localRaised.target a b :=
  minimal_loss_of_zero_state_iff translation inverse distinct terminal hidden_weight prescribed_mask
    reference_feasible (fun _ included => zero_state_iff included)

private theorem missing_raised_left : ¬ IsCut total (insert e (insert a reference)) :=
  no_cut_of_blocked_sweep (base := runOf [x, y]) (suffix := [a, e]) inverse distinct
    (by decide) (by decide) rfl (by decide) (by decide)

theorem pair_left_obstruction : EdgeObstruction total residual e reference a :=
  ⟨by decide, ⟨reference_square.base, reference_square.left, reference_square.leftFresh, rfl⟩,
    reference_raised, missing_raised_left⟩

end HiddenGap

end Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.translation' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.translation

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.hidden_weight' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.hidden_weight

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.prescribed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.prescribed_mask

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.inverse_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.inverse

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.all_states_reachable' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.terminal' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.terminal

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.distinct' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.distinct

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.reference_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.reference_feasible

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.zero_state_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.zero_state_iff

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.reference_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.reference_lost

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.pair_left_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.pair_left_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.singleton_union_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.Nonunion.singleton_union_failure

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.translation' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.translation

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.hidden_weight' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.hidden_weight

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.prescribed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.prescribed_mask

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.inverse_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.inverse

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.all_states_reachable' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.terminal' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.terminal

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.distinct' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.distinct

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.reference_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.reference_feasible

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.zero_state_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.zero_state_iff

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.reference_lost' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.reference_lost

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.pair_left_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.pair_left_obstruction

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.empty_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.empty_feasible

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.singleton_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.singleton_faces

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.feasible_iff_empty_or_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.feasible_iff_empty_or_reference

/--
info: 'Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.no_feasible_one_name_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples.HiddenGap.no_feasible_one_name_path
