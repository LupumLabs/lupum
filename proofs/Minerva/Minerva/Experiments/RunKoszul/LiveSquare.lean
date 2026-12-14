import Minerva.Experiments.RunKoszul.LiveHiding

/-!
# Actual square contexts for live occurrence hiding

Safety is equivalent to preserving the visible declaration at every actual
residual square whose base admits the hidden occurrence. Local preservation
implies safety by induction on intervals of cuts.
The argument uses the inverse cube law through witnessed division, intersection
closure, and the completeness of the ending graph.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}

/-- Four actual cuts in a single class, with two distinct extensions at the base. -/
structure ActualSquare (total : RunClass A source) (K : Finset Event) (a b : Event) : Prop where
  distinct : a ≠ b
  leftFresh : a ∉ K
  rightFresh : b ∉ K
  base : IsCut total K
  left : IsCut total (insert a K)
  right : IsCut total (insert b K)
  top : IsCut total (insert b (insert a K))

/-- A residual square with an actual hidden-present prefix over its base. -/
structure SquareContext (total residual : RunClass A source) (hidden : Event)
    (K : Finset Event) (a b : Event) (raised : RunClass A source) : Prop where
  square : ActualSquare residual K a b
  raisedPrefix : Prefix total raised
  raisedNames : occurrences raised = insert hidden K

/-- Preserve the visible declaration only at residual squares whose base can
already contain the hidden occurrence. -/
def PreservesActualSquares (total residual : RunClass A source) (hidden : Event) : Prop :=
  ∀ ⦃K a b raised⦄, SquareContext total residual hidden K a b raised →
    A.declared raised.target a b

private theorem append_subset {total : RunClass A source} {event : Event} {X Y : Finset Event}
    (step : Append total event X Y) : X ⊆ Y :=
  step.added.symm ▸ Finset.subset_insert _ _

private theorem append_path_subset {total : RunClass A source} {X Y : Finset Event}
    (path : Relation.ReflTransGen (fun S T => ∃ event, Append total event S T) X Y) :
    X ⊆ Y := by
  induction path with
  | refl => exact Finset.Subset.rfl
  | tail _ edge ih =>
    obtain ⟨_, step⟩ := edge
    exact ih.trans (append_subset step)

private theorem append_source_eq_erase {total : RunClass A source} {event : Event} {X Y : Finset Event}
    (step : Append total event X Y) : X = Y.erase event := by
  rw [step.added, Finset.erase_insert step.fresh]

/-- Two different final appends into a cut give the two side sets over
their intersection. This statement uses only the named cut differences. -/
private theorem insert_inter_of_appends {total : RunClass A source}
    {L M T : Finset Event} {a b : Event} (left : Append total a L T)
    (right : Append total b M T) (different : a ≠ b) :
    L = insert b (L ∩ M) := by
  have inTop : b ∈ T := by rw [right.added]; exact Finset.mem_insert_self _ _
  have inLeft : b ∈ L := by simpa [left.added, different.symm] using inTop
  apply Finset.Subset.antisymm
  · intro x inLeft
    by_cases same : x = b
    · subst x
      exact Finset.mem_insert_self _ _
    · have inTop := append_subset left inLeft
      rw [right.added, Finset.mem_insert] at inTop
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨inLeft, inTop.resolve_left same⟩)
  · intro x member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact inLeft
    · exact (Finset.mem_inter.mp member).1

variable [∀ state a b, Decidable (A.declared state a b)]

private theorem snoc_of_prefixes (inverse : InverseCube A source)
    {total head next : RunClass A source} {X Y : Finset Event} {event : Event}
    (distinct : Distinct total) (headPrefix : Prefix total head) (nextPrefix : Prefix total next)
    (headNames : occurrences head = X) (nextNames : occurrences next = Y)
    (step : Append total event X Y) : Snoc head event next := by
  obtain ⟨first, last, firstPrefix, lastPrefix, firstNames, lastNames, append⟩ :=
    step.snoc inverse distinct
  rw [Prefix.eq_of_occurrences inverse distinct firstPrefix headPrefix
    (firstNames.trans headNames.symm),
    Prefix.eq_of_occurrences inverse distinct lastPrefix nextPrefix
      (lastNames.trans nextNames.symm)] at append
  exact append

/-- An actual two-occurrence interval forces the corresponding declaration.
The two orders give distinct ending cells of the top prefix class. -/
theorem ActualSquare.declared_at (inverse : InverseCube A source)
    {total head : RunClass A source} {K : Finset Event} {a b : Event}
    (distinct : Distinct total) (square : ActualSquare total K a b)
    (headPrefix : Prefix total head) (headNames : occurrences head = K) :
    A.declared head.target a b := by
  obtain ⟨left, leftPrefix, leftNames⟩ := exists_prefix_of_cut square.left
  obtain ⟨right, rightPrefix, rightNames⟩ := exists_prefix_of_cut square.right
  obtain ⟨top, topPrefix, topNames⟩ := exists_prefix_of_cut square.top
  have first := snoc_of_prefixes inverse distinct headPrefix leftPrefix headNames leftNames
    ⟨square.base, square.left, square.leftFresh, rfl⟩
  have leftTop : Snoc left b top :=
    snoc_of_prefixes inverse distinct leftPrefix topPrefix leftNames topNames
      ⟨square.left, square.top, by simp [square.distinct.symm, square.rightFresh], rfl⟩
  have rightTop : Snoc right a top :=
    snoc_of_prefixes inverse distinct rightPrefix topPrefix rightNames topNames
      ⟨square.right, square.top, by simp [square.distinct, square.leftFresh], Finset.insert_comm _ _ _⟩
  let leftEnd : EndingCell top := ⟨left, b, leftTop⟩
  let rightEnd : EndingCell top := ⟨right, a, rightTop⟩
  have different : leftEnd ≠ rightEnd := fun same =>
    square.distinct.symm (congrArg EndingCell.event same)
  obtain ⟨edge⟩ := (inverse_endings inverse top).2 different
  have sameBase := snoc_right_cancel inverse edge.leftPrefix first
  exact sameBase ▸ edge.declared

/-- A declared exchange and the two consecutive appends on one side of a
square give the other intermediate cut. -/
private theorem alternate_cut (inverse : InverseCube A source)
    {total head : RunClass A source} {K L T : Finset Event} {a b : Event}
    (distinct : Distinct total) (headPrefix : Prefix total head) (headNames : occurrences head = K)
    (first : Append total a K L) (second : Append total b L T)
    (declared : A.declared head.target a b) : IsCut total (insert b K) := by
  obtain ⟨left, leftPrefix, leftNames⟩ := exists_prefix_of_cut first.target
  obtain ⟨top, topPrefix, topNames⟩ := exists_prefix_of_cut second.target
  have intoLeft := snoc_of_prefixes inverse distinct headPrefix leftPrefix headNames leftNames first
  have intoTop := snoc_of_prefixes inverse distinct leftPrefix topPrefix leftNames topNames second
  obtain ⟨_, _, opposite⟩ := A.square declared
  cases step : A.step head.target b with
  | none => simp [step] at opposite
  | some state =>
    obtain ⟨right, intoRight, _⟩ := Snoc.exists_of_step step
    have rightTop := intoLeft.exchange intoTop intoRight declared
    have rightPrefix := topPrefix.trans ((Prefix.refl right).of_snoc rightTop)
    simpa only [snoc_occurrences intoRight, headNames] using rightPrefix.isCut distinct

private theorem last_append (inverse : InverseCube A source)
    {total : RunClass A source} {X Y : Finset Event} (distinct : Distinct total)
    (before : IsCut total X) (after : IsCut total Y) (included : X ⊆ Y) (different : X ≠ Y) :
    ∃ L event, X ⊆ L ∧ Append total event L Y := by
  cases append_path_of_subset inverse distinct before after included with
  | refl => exact (different rfl).elim
  | tail path edge =>
    obtain ⟨event, step⟩ := edge
    exact ⟨_, event, append_path_subset path, step⟩

private theorem raised_square (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {K : Finset Event} {a b : Event}
    {raised : RunClass A source} (distinct : Distinct total) (ending : Snoc residual hidden total)
    (context : SquareContext total residual hidden K a b raised)
    (liftLeft : IsCut total (insert hidden (insert a K)))
    (liftRight : IsCut total (insert hidden (insert b K)))
    (liftTop : IsCut total (insert hidden (insert b (insert a K)))) :
    ActualSquare total (insert hidden K) a b where
  distinct := context.square.distinct
  leftFresh := by
    have visible : a ≠ hidden := fun same =>
      ((residual_cut_iff inverse distinct ending).mp context.square.left).2
        (same ▸ Finset.mem_insert_self a K)
    simp [visible, context.square.leftFresh]
  rightFresh := by
    have visible : b ≠ hidden := fun same =>
      ((residual_cut_iff inverse distinct ending).mp context.square.right).2
        (same ▸ Finset.mem_insert_self b K)
    simp [visible, context.square.rightFresh]
  base := context.raisedNames ▸ context.raisedPrefix.isCut distinct
  left := by simpa only [Finset.insert_comm hidden a] using liftLeft
  right := by simpa only [Finset.insert_comm hidden b] using liftRight
  top := by simpa only [Finset.insert_comm hidden a, Finset.insert_comm hidden b] using liftTop

/-- Safety forces the shifted declaration on every actual square. -/
theorem preserves_actual_squares_of_safe (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (safe : Safe total residual hidden) : PreservesActualSquares total residual hidden := by
  intro K a b raised context
  have square := context.square
  have baseCut : IsCut total (insert hidden K) :=
    context.raisedNames ▸ context.raisedPrefix.isCut distinct
  have upward := (safe_iff_upwardClosed inverse distinct ending).mp safe
  have leftCut := upward square.base square.left (Finset.subset_insert _ _) baseCut
  have rightCut := upward square.base square.right (Finset.subset_insert _ _) baseCut
  have topCut := upward square.base square.top
    ((Finset.subset_insert a K).trans (Finset.subset_insert b (insert a K))) baseCut
  exact (raised_square inverse distinct ending context leftCut rightCut topCut).declared_at
    inverse distinct context.raisedPrefix context.raisedNames

/-- A lost declaration at an actual residual square witnesses a failed lift. -/
theorem not_safe_of_lost_declaration (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {K : Finset Event} {a b : Event}
    {raised : RunClass A source} (distinct : Distinct total) (ending : Snoc residual hidden total)
    (context : SquareContext total residual hidden K a b raised)
    (lost : ¬ A.declared raised.target a b) : ¬ Safe total residual hidden :=
  fun safe => lost (preserves_actual_squares_of_safe inverse distinct ending safe context)

/-- A lost declaration produces a named missing-lift edge on the very square
that witnesses the loss. If both side cuts lift, the top cut is absent. -/
theorem edge_obstruction_of_lost_declaration (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {K : Finset Event} {a b : Event}
    {raised : RunClass A source} (distinct : Distinct total) (ending : Snoc residual hidden total)
    (context : SquareContext total residual hidden K a b raised)
    (lost : ¬ A.declared raised.target a b) :
    EdgeObstruction total residual hidden K a ∨
      EdgeObstruction total residual hidden K b ∨
      EdgeObstruction total residual hidden (insert a K) b := by
  classical
  have square := context.square
  have baseCut : IsCut total (insert hidden K) :=
    context.raisedNames ▸ context.raisedPrefix.isCut distinct
  have leftVisible : a ≠ hidden := fun same =>
    ((residual_cut_iff inverse distinct ending).mp square.left).2
      (same ▸ Finset.mem_insert_self a K)
  have rightVisible : b ≠ hidden := fun same =>
    ((residual_cut_iff inverse distinct ending).mp square.right).2
      (same ▸ Finset.mem_insert_self b K)
  by_cases liftLeft : IsCut total (insert hidden (insert a K))
  · by_cases liftRight : IsCut total (insert hidden (insert b K))
    · refine Or.inr (Or.inr ⟨rightVisible,
        ⟨square.left, square.top, by simp [square.distinct.symm, square.rightFresh], rfl⟩,
        liftLeft, ?_⟩)
      intro liftTop
      have raised := raised_square inverse distinct ending context liftLeft liftRight liftTop
      exact lost (raised.declared_at inverse distinct context.raisedPrefix context.raisedNames)
    · exact Or.inr (Or.inl ⟨rightVisible, ⟨square.base, square.right, square.rightFresh, rfl⟩,
        baseCut, liftRight⟩)
  · exact Or.inl ⟨leftVisible, ⟨square.base, square.left, square.leftFresh, rfl⟩,
      baseCut, liftLeft⟩

private theorem lift_interval (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (preserve : PreservesActualSquares total residual hidden) {X Z T : Finset Event}
    (start : IsCut residual X) (middle : IsCut residual Z) (finish : IsCut residual T)
    (below : X ⊆ Z) (above : Z ⊆ T) (liftStart : IsCut total (insert hidden X))
    (liftFinish : IsCut total (insert hidden T)) : IsCut total (insert hidden Z) := by
  have distinctResidual := distinct_of_snoc distinct ending
  have omits {B : Finset Event} (cut : IsCut residual B) : hidden ∉ B :=
    ((residual_cut_iff inverse distinct ending).mp cut).2
  suffices bounded : ∀ n (T X Z : Finset Event), T.card = n →
      IsCut residual X → IsCut residual Z → IsCut residual T → X ⊆ Z → Z ⊆ T →
      IsCut total (insert hidden X) → IsCut total (insert hidden T) →
      IsCut total (insert hidden Z) from
    bounded T.card T X Z rfl start middle finish below above liftStart liftFinish
  clear start middle finish below above liftStart liftFinish X Z T
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T X Z size start middle finish below above liftStart liftFinish
    by_cases equal : Z = T
    · exact equal.symm ▸ liftFinish
    have startNe : X ≠ T := fun same =>
      equal (Finset.Subset.antisymm above (same ▸ below))
    have liftedNe : insert hidden X ≠ insert hidden T := fun same => by
      apply startNe
      simpa only [Finset.erase_insert (omits start), Finset.erase_insert (omits finish)]
        using congrArg (fun cut : Finset Event => cut.erase hidden) same
    -- Keep one last append in each system. On the concrete side, it is visible
    -- because the lower endpoint already contains the hidden occurrence.
    obtain ⟨M, b, middleInM, fromM⟩ :=
      last_append inverse distinctResidual middle finish above equal
    obtain ⟨concreteL, a, startInL, concreteAppend⟩ :=
      last_append inverse distinct liftStart liftFinish
        (Finset.insert_subset_insert _ (below.trans above)) liftedNe
    have present : hidden ∈ concreteL := startInL (Finset.mem_insert_self _ _)
    have visible : a ≠ hidden := fun same => concreteAppend.fresh (same.symm ▸ present)
    let L := concreteL.erase hidden
    have fromL : Append residual a L T := by
      simpa only [L, Finset.erase_insert (omits finish)] using
        project_append inverse distinct ending visible concreteAppend
    have liftL : IsCut total (insert hidden L) := by
      simpa only [L, Finset.insert_erase present] using concreteAppend.source
    have startInL' : X ⊆ L := fun x member =>
      Finset.mem_erase.mpr ⟨fun same => omits start (same ▸ member),
        startInL (Finset.mem_insert_of_mem member)⟩
    have smaller {B : Finset Event} {event : Event} (step : Append residual event B T) :
        B.card < n := by
      rw [← size, step.added, Finset.card_insert_of_notMem step.fresh]
      exact Nat.lt_succ_self _
    by_cases sameEvent : a = b
    · subst b
      have sameSide := (append_source_eq_erase fromL).trans (append_source_eq_erase fromM).symm
      exact ih M.card (smaller fromM) M X Z rfl start middle fromM.source below middleInM
        liftStart (sameSide ▸ liftL)
    -- The sides meet in an actual residual cut. The smaller interval on the
    -- concrete side supplies its hidden-present prefix.
    let K := L ∩ M
    have cutK := cut_inter inverse distinctResidual fromL.source fromM.source
    have startInK := Finset.subset_inter startInL' (below.trans middleInM)
    have liftK := ih L.card (smaller fromL) L X K rfl start cutK fromL.source
      startInK Finset.inter_subset_left liftStart liftL
    have leftNames : L = insert b K := insert_inter_of_appends fromL fromM sameEvent
    have rightNames : M = insert a K := by
      simpa only [K, Finset.inter_comm M L] using
        insert_inter_of_appends fromM fromL (Ne.symm sameEvent)
    have topNames : T = insert a (insert b K) := fromL.added.trans (congrArg (insert a) leftNames)
    have freshLeft : b ∉ K := fun member => fromM.fresh (Finset.mem_inter.mp member).2
    have freshRight : a ∉ K := fun member => fromL.fresh (Finset.mem_inter.mp member).1
    have square : ActualSquare residual K b a := {
      distinct := (Ne.symm sameEvent)
      leftFresh := freshLeft
      rightFresh := freshRight
      base := cutK
      left := leftNames ▸ fromL.source
      right := rightNames ▸ fromM.source
      top := topNames ▸ finish }
    obtain ⟨raised, raisedPrefix, raisedNames⟩ := exists_prefix_of_cut liftK
    have declaration := preserve ⟨square, raisedPrefix, raisedNames⟩
    have bVisible : b ≠ hidden := fun same =>
      omits finish (same ▸ (fromM.added.symm ▸ Finset.mem_insert_self b M))
    have intoL : Append total b (insert hidden K) (insert hidden L) :=
      ⟨liftK, liftL, by simp [bVisible, freshLeft], by rw [leftNames, Finset.insert_comm hidden b]⟩
    have intoTop : Append total a (insert hidden L) (insert hidden T) :=
      ⟨liftL, liftFinish, by simp [visible, fromL.fresh],
        by rw [fromL.added, Finset.insert_comm hidden a]⟩
    have liftM : IsCut total (insert hidden M) := by
      rw [rightNames, Finset.insert_comm hidden a]
      exact alternate_cut inverse distinct raisedPrefix raisedNames intoL intoTop declaration
    exact ih M.card (smaller fromM) M X Z rfl start middle fromM.source below middleInM liftStart liftM

/-- Local preservation transports the hidden-present status between any two
comparable residual cuts, using the full cut as the upper endpoint. -/
theorem safe_of_preserves_actual_squares (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (preserve : PreservesActualSquares total residual hidden) : Safe total residual hidden := by
  apply (safe_iff_upwardClosed inverse distinct ending).mpr
  intro X Z start middle included liftStart
  have finish := (Prefix.refl residual).isCut (distinct_of_snoc distinct ending)
  have liftFinish := (Prefix.refl total).isCut distinct
  rw [snoc_occurrences ending] at liftFinish
  exact lift_interval inverse distinct ending preserve start middle finish included (cut_subset middle)
    liftStart liftFinish

/-- The named erasure is safe exactly when no actual residual square with
a hidden-present base loses its declaration. -/
theorem safe_iff_preserves_actual_squares (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    Safe total residual hidden ↔ PreservesActualSquares total residual hidden :=
  ⟨preserves_actual_squares_of_safe inverse distinct ending,
    safe_of_preserves_actual_squares inverse distinct ending⟩

/-- Unsafety is witnessed by an actual square and an absent shifted declaration. -/
theorem not_safe_iff_lost_declaration (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total) :
    ¬ Safe total residual hidden ↔
      ∃ K a b raised, SquareContext total residual hidden K a b raised ∧
        ¬ A.declared raised.target a b := by
  classical
  rw [safe_iff_preserves_actual_squares inverse distinct ending]
  simp [PreservesActualSquares]

/-- The raw state at the raised prefix is the actual hidden transition
from the residual base of the square. -/
theorem SquareContext.base_step (inverse : InverseCube A source)
    {total residual head raised : RunClass A source} {hidden : Event}
    {K : Finset Event} {a b : Event} (distinct : Distinct total)
    (ending : Snoc residual hidden total)
    (context : SquareContext total residual hidden K a b raised)
    (headPrefix : Prefix residual head) (headNames : occurrences head = K) :
    A.step head.target hidden = some raised.target := by
  obtain ⟨cut, fresh⟩ := (residual_cut_iff inverse distinct ending).mp context.square.base
  have raisedCut : IsCut total (insert hidden K) :=
    context.raisedNames ▸ context.raisedPrefix.isCut distinct
  exact (snoc_of_prefixes inverse distinct (headPrefix.of_snoc ending) context.raisedPrefix
    headNames context.raisedNames ⟨cut, raisedCut, fresh, rfl⟩).target

/-- Global preservation of retained-pair declarations along the hidden
transition suffices. Only reachable states need to be checked. -/
theorem safe_of_preserves_declarations (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (preserve : ∀ (base : Run A source) ⦃a b : Event⦄ ⦃next : State⦄,
      a ∈ occurrences residual → b ∈ occurrences residual →
      A.step base.target hidden = some next → A.declared base.target a b → A.declared next a b) :
    Safe total residual hidden := by
  apply safe_of_preserves_actual_squares inverse distinct ending
  intro K a b raised context
  obtain ⟨head, headPrefix, headNames⟩ := exists_prefix_of_cut context.square.base
  have declaration := context.square.declared_at inverse (distinct_of_snoc distinct ending)
    headPrefix headNames
  have step := context.base_step inverse distinct ending headPrefix headNames
  obtain ⟨run, represents⟩ := Quotient.exists_rep head
  have state : run.target = head.target := congrArg RunClass.target represents
  exact preserve run (cut_subset context.square.left (Finset.mem_insert_self _ _))
    (cut_subset context.square.right (Finset.mem_insert_self _ _))
    (state.symm ▸ step) (state.symm ▸ declaration)

/-- An occurrence whose transition is the identity wherever it executes from
a reachable state is safe to erase when it is endable. -/
theorem safe_of_hidden_identity (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (identity : ∀ (base : Run A source) ⦃next : State⦄,
      A.step base.target hidden = some next → next = base.target) :
    Safe total residual hidden := by
  apply safe_of_preserves_declarations inverse distinct ending
  intro base a b next _ _ step declared
  exact (identity base step).symm ▸ declared

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ActualSquare.declared_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.ActualSquare.declared_at

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.preserves_actual_squares_of_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.preserves_actual_squares_of_safe

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_of_lost_declaration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_of_lost_declaration

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.edge_obstruction_of_lost_declaration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.edge_obstruction_of_lost_declaration

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_preserves_actual_squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_preserves_actual_squares

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_preserves_actual_squares' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_iff_preserves_actual_squares

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_lost_declaration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.not_safe_iff_lost_declaration

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.base_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.SquareContext.base_step

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_preserves_declarations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_preserves_declarations

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.safe_of_hidden_identity
