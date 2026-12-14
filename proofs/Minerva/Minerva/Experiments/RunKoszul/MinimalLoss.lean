import Minerva.Experiments.RunKoszul.LiveSquare
import Mathlib.Data.Nat.Find

/-!
# Minimal lost squares for live occurrence hiding

A loss with an inclusion-minimal base across all retained pairs has a safe
erasure inside the prefix ending at that base plus the hidden occurrence.
The safe prefix makes the feasible bases below this loss accessible and
identifies the least set of names that generates the base.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

universe u v

variable {State : Type u} {Event : Type v} [DecidableEq Event]
variable {A : Automaton State Event} {source : State}
variable [∀ state a b, Decidable (A.declared state a b)]

/-- The cuts of a concrete prefix are exactly the original cuts on its names. -/
theorem Prefix.cut_iff (inverse : InverseCube A source)
    {total head : RunClass A source} {Y : Finset Event}
    (distinct : Distinct total) (headPrefix : Prefix total head) :
    IsCut head Y ↔ IsCut total Y ∧ Y ⊆ occurrences head := by
  constructor
  · intro cut
    obtain ⟨initial, inside, names⟩ := exists_prefix_of_cut cut
    exact ⟨names ▸ (headPrefix.trans inside).isCut distinct, cut_subset cut⟩
  · rintro ⟨cut, subset⟩
    obtain ⟨initial, inside, names⟩ := exists_prefix_of_cut cut
    exact names ▸ (Prefix.of_subset inverse distinct inside headPrefix
      (names.symm ▸ subset)).isCut (headPrefix.distinct distinct)

/-- A lost square is globally inclusion-minimal when every square with a
strictly smaller base preserves its declaration, for any retained pair. -/
structure MinimalLostContext (total residual : RunClass A source) (hidden : Event)
    (K : Finset Event) (a b : Event) (raised : RunClass A source) : Prop where
  context : SquareContext total residual hidden K a b raised
  lost : ¬ A.declared raised.target a b
  minimal : ∀ ⦃H c d localRaised⦄, H ⊂ K →
    SquareContext total residual hidden H c d localRaised → A.declared localRaised.target c d

/-- Every unsafe erasure has a loss of least base cardinality across pairs. -/
theorem exists_minimal_lost_context (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (failed : ¬ Safe total residual hidden) :
    ∃ K a b raised, MinimalLostContext total residual hidden K a b raised := by
  classical
  let losesAt (n : Nat) := ∃ K a b raised, (K : Finset Event).card = n ∧
    SquareContext total residual hidden K a b raised ∧ ¬ A.declared raised.target a b
  have someLoss : ∃ n, losesAt n := by
    obtain ⟨K, a, b, raised, context, lost⟩ :=
      (not_safe_iff_lost_declaration inverse distinct ending).mp failed
    exact ⟨K.card, K, a, b, raised, rfl, context, lost⟩
  obtain ⟨K, a, b, raised, size, context, lost⟩ := Nat.find_spec someLoss
  refine ⟨K, a, b, raised, context, lost, ?_⟩
  intro H c d localRaised proper square
  by_contra absent
  have smaller : H.card < Nat.find someLoss := size ▸ Finset.card_lt_card proper
  exact Nat.find_min someLoss smaller ⟨H, c, d, localRaised, rfl, square, absent⟩

/-- The hidden-present prefix of the context ends in the hidden name after
the residual base. -/
theorem SquareContext.base_ending (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event}
    {K : Finset Event} {a b : Event} (distinct : Distinct total)
    (ending : Snoc residual hidden total) (context : SquareContext total residual hidden K a b raised) :
    ∃ base, Prefix residual base ∧ occurrences base = K ∧ Snoc base hidden raised := by
  have fresh := ((residual_cut_iff inverse distinct ending).mp context.square.base).2
  have step : Append total hidden K (insert hidden K) :=
    ⟨context.square.base.of_snoc ending,
      context.raisedNames ▸ context.raisedPrefix.isCut distinct, fresh, rfl⟩
  obtain ⟨base, next, before, after, baseNames, nextNames, append⟩ := step.snoc inverse distinct
  have same := Prefix.eq_of_occurrences inverse distinct after context.raisedPrefix
    (nextNames.trans context.raisedNames.symm)
  exact ⟨base, before.erase_terminal inverse ending distinct (baseNames.symm ▸ fresh),
    baseNames, same ▸ append⟩

/-- Erasure inside the concrete raised prefix of a globally minimal loss is
safe. A local loss would have a smaller base, since it omits its own two
retained square names. -/
theorem MinimalLostContext.safe_prefix (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event}
    {K : Finset Event} {a b : Event} (distinct : Distinct total)
    (ending : Snoc residual hidden total) (loss : MinimalLostContext total residual hidden K a b raised) :
    ∃ base, Prefix residual base ∧ occurrences base = K ∧ Snoc base hidden raised ∧
      Safe raised base hidden := by
  obtain ⟨base, basePrefix, baseNames, localEnding⟩ := loss.context.base_ending inverse distinct ending
  refine ⟨base, basePrefix, baseNames, localEnding, ?_⟩
  apply safe_of_preserves_actual_squares inverse (loss.context.raisedPrefix.distinct distinct) localEnding
  intro H c d localRaised localContext
  have residualDistinct := distinct_of_snoc distinct ending
  have hereditary {Y : Finset Event} (cut : IsCut base Y) : IsCut residual Y :=
    ((basePrefix.cut_iff inverse residualDistinct).mp cut).1
  have below : H ⊆ K := baseNames ▸ cut_subset localContext.square.base
  have present : c ∈ K :=
    baseNames ▸ cut_subset localContext.square.left (Finset.mem_insert_self _ _)
  have proper := Finset.ssubset_iff_subset_ne.mpr
    ⟨below, fun same => localContext.square.leftFresh (same.symm ▸ present)⟩
  have square := localContext.square
  exact loss.minimal proper ⟨⟨square.distinct, square.leftFresh, square.rightFresh,
    hereditary square.base, hereditary square.left, hereditary square.right, hereditary square.top⟩,
    loss.context.raisedPrefix.trans localContext.raisedPrefix, localContext.raisedNames⟩

/-- A base is feasible for the pair if all faces required by an actual square
context exist. -/
def FeasibleContext (total residual : RunClass A source) (hidden : Event)
    (K : Finset Event) (a b : Event) : Prop :=
  ∃ raised, SquareContext total residual hidden K a b raised

theorem FeasibleContext.inter (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {X Y : Finset Event} {a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (left : FeasibleContext total residual hidden X a b)
    (right : FeasibleContext total residual hidden Y a b) :
    FeasibleContext total residual hidden (X ∩ Y) a b := by
  obtain ⟨_, first⟩ := left
  obtain ⟨_, second⟩ := right
  have inter {U V : Finset Event} : IsCut residual U → IsCut residual V → IsCut residual (U ∩ V) :=
    cut_inter inverse (distinct_of_snoc distinct ending)
  have firstRaised := first.raisedNames ▸ first.raisedPrefix.isCut distinct
  have secondRaised := second.raisedNames ▸ second.raisedPrefix.isCut distinct
  have bothRaised : IsCut total (insert hidden (X ∩ Y)) := by
    rw [Finset.insert_inter_distrib]
    exact cut_inter inverse distinct firstRaised secondRaised
  obtain ⟨raised, raisedPrefix, raisedNames⟩ := exists_prefix_of_cut bothRaised
  refine ⟨raised, ⟨⟨first.square.distinct,
    fun member => first.square.leftFresh (Finset.inter_subset_left member),
    fun member => first.square.rightFresh (Finset.inter_subset_left member),
    inter first.square.base second.square.base, ?_, ?_, ?_⟩, raisedPrefix, raisedNames⟩⟩
  · rw [Finset.insert_inter_distrib]
    exact inter first.square.left second.square.left
  · rw [Finset.insert_inter_distrib]
    exact inter first.square.right second.square.right
  · rw [Finset.insert_inter_distrib, Finset.insert_inter_distrib]
    exact inter first.square.top second.square.top

/-- Below a globally minimal loss, a base is feasible precisely when it
contains the local enabling minimum and its two-name extension is a cut. -/
theorem MinimalLostContext.feasible_iff_above (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event}
    {K : Finset Event} {a b : Event} (distinct : Distinct total)
    (ending : Snoc residual hidden total) (loss : MinimalLostContext total residual hidden K a b raised) :
    ∃ B : Finset Event, ∀ ⦃H⦄, H ⊆ K →
      (FeasibleContext total residual hidden H a b ↔
        B ⊆ H ∧ IsCut residual (insert b (insert a H))) := by
  obtain ⟨base, basePrefix, baseNames, localEnding, safe⟩ := loss.safe_prefix inverse distinct ending
  have raisedDistinct := loss.context.raisedPrefix.distinct distinct
  obtain ⟨B, minimum⟩ := exists_hidden_minimum inverse raisedDistinct localEnding
  have principal := (safe_iff_principal inverse raisedDistinct localEnding minimum).mp safe
  have residualDistinct := distinct_of_snoc distinct ending
  have topSquare := loss.context.square
  refine ⟨B, fun {H} included => ⟨?_, ?_⟩⟩
  · rintro ⟨_, context⟩
    have localBase : IsCut base H := (basePrefix.cut_iff inverse residualDistinct).mpr
      ⟨context.square.base, baseNames.symm ▸ included⟩
    have present : IsCut raised (insert hidden H) :=
      (loss.context.raisedPrefix.cut_iff inverse distinct).mpr
        ⟨context.raisedNames ▸ context.raisedPrefix.isCut distinct,
          loss.context.raisedNames.symm ▸ Finset.insert_subset_insert _ included⟩
    exact ⟨(principal localBase).mp present, context.square.top⟩
  · rintro ⟨contains, double⟩
    have headCut := cut_inter inverse residualDistinct double topSquare.base
    rw [Finset.insert_inter_of_notMem topSquare.rightFresh,
      Finset.insert_inter_of_notMem topSquare.leftFresh, Finset.inter_eq_left.mpr included] at headCut
    have rightNotLeft : b ∉ insert a K := by simp [topSquare.distinct.symm, topSquare.rightFresh]
    have leftNotRight : a ∉ insert b K := by simp [topSquare.distinct, topSquare.leftFresh]
    have leftCut := cut_inter inverse residualDistinct double topSquare.left
    rw [Finset.insert_inter_of_notMem rightNotLeft,
      Finset.inter_eq_left.mpr (Finset.insert_subset_insert a included)] at leftCut
    have rightCut := cut_inter inverse residualDistinct double topSquare.right
    rw [Finset.insert_comm b a H, Finset.insert_inter_of_notMem leftNotRight,
      Finset.inter_eq_left.mpr (Finset.insert_subset_insert b included)] at rightCut
    have localBase : IsCut base H := (basePrefix.cut_iff inverse residualDistinct).mpr
      ⟨headCut, baseNames.symm ▸ included⟩
    have present := ((loss.context.raisedPrefix.cut_iff inverse distinct).mp
      ((principal localBase).mpr contains)).1
    obtain ⟨next, nextPrefix, nextNames⟩ := exists_prefix_of_cut present
    exact ⟨next, ⟨⟨topSquare.distinct, fun inside => topSquare.leftFresh (included inside),
      fun inside => topSquare.rightFresh (included inside), headCut, leftCut, rightCut, double⟩,
      nextPrefix, nextNames⟩⟩

/-- Between two distinct comparable feasible bases below the loss, one can
delete a name from the upper base while staying above the lower base. -/
theorem MinimalLostContext.exists_feasible_erase (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event} {H L K : Finset Event} {a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised)
    (lower : FeasibleContext total residual hidden H a b)
    (upper : FeasibleContext total residual hidden L a b) (proper : H ⊂ L) (below : L ⊆ K) :
    ∃ x ∈ L, x ∉ H ∧ FeasibleContext total residual hidden (L.erase x) a b := by
  obtain ⟨_, collapse⟩ := loss.feasible_iff_above inverse distinct ending
  have included := (Finset.ssubset_iff_subset_ne.mp proper).1
  have ⟨bottomInH, fromCut⟩ := (collapse (included.trans below)).mp lower
  have toCut := ((collapse below).mp upper).2
  obtain ⟨_, top⟩ := upper
  have different : insert b (insert a L) ≠ insert b (insert a H) := by
    intro same
    obtain ⟨x, present, absent⟩ := Finset.exists_of_ssubset proper
    have notA : x ≠ a := fun equal => top.square.leftFresh (equal ▸ present)
    have notB : x ≠ b := fun equal => top.square.rightFresh (equal ▸ present)
    have inside : x ∈ insert b (insert a H) :=
      same ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem present)
    simp [notA, notB, absent] at inside
  have path := append_path_of_subset inverse (distinct_of_snoc distinct ending) fromCut toCut
    (Finset.insert_subset_insert b (Finset.insert_subset_insert a included))
  obtain ⟨prior, before, x, step⟩ := path.cases_tail.resolve_left different
  have kept : insert b (insert a H) ⊆ prior := by
    clear step
    induction before with
    | refl => exact Finset.Subset.rfl
    | tail _ edge ih =>
      obtain ⟨event, append⟩ := edge
      exact ih.trans (append.added.symm ▸ Finset.subset_insert event _)
  have aNe : a ≠ x := fun same => step.fresh
    (same ▸ kept (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have bNe : b ≠ x := fun same => step.fresh (same ▸ kept (Finset.mem_insert_self _ _))
  have inFace : x ∈ insert b (insert a L) := step.added.symm ▸ Finset.mem_insert_self _ _
  have inL : x ∈ L := by simpa [aNe.symm, bNe.symm] using inFace
  have absent : x ∉ H := fun inside =>
    step.fresh (kept (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem inside)))
  have priorNames : prior = insert b (insert a (L.erase x)) := by
    have erased := congrArg (fun Y : Finset Event => Y.erase x) step.added
    simpa only [Finset.erase_insert_of_ne bNe, Finset.erase_insert_of_ne aNe,
      Finset.erase_insert step.fresh] using erased.symm
  exact ⟨x, inL, absent, (collapse ((Finset.erase_subset _ _).trans below)).mpr
    ⟨bottomInH.trans (Finset.subset_erase.mpr ⟨included, absent⟩), priorNames ▸ step.source⟩⟩

/-- Comparable feasible bases below a globally minimal loss are joined by
single-name appends through feasible bases in the same interval. -/
theorem MinimalLostContext.feasible_append_path (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event} {H L K : Finset Event} {a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised)
    (lower : FeasibleContext total residual hidden H a b)
    (upper : FeasibleContext total residual hidden L a b) (included : H ⊆ L) (below : L ⊆ K) :
    Relation.ReflTransGen (fun X Y => ∃ x, Append residual x X Y ∧
      FeasibleContext total residual hidden X a b ∧ FeasibleContext total residual hidden Y a b ∧
      Y ⊆ K) H L := by
  revert upper included below
  refine Finset.strongInductionOn L ?_
  intro L ih upper included below
  by_cases same : H = L
  · subst L
    exact .refl
  · have proper := Finset.ssubset_iff_subset_ne.mpr ⟨included, same⟩
    obtain ⟨x, present, absent, previous⟩ :=
      loss.exists_feasible_erase inverse distinct ending lower upper proper below
    have kept := Finset.subset_erase.mpr ⟨included, absent⟩
    have previousBelow := (Finset.erase_subset x L).trans below
    have append : Append residual x (L.erase x) L := by
      obtain ⟨_, before⟩ := previous
      obtain ⟨_, after⟩ := upper
      exact ⟨before.square.base, after.square.base, Finset.notMem_erase _ _,
        (Finset.insert_erase present).symm⟩
    exact .tail (ih _ (Finset.erase_ssubset present) previous kept previousBelow)
      ⟨x, append, previous, upper, below⟩

/-- The removable names of a feasible top are its extreme points. -/
noncomputable def contextExtremes (total residual : RunClass A source) (hidden : Event)
    (K : Finset Event) (a b : Event) : Finset Event := by
  classical
  exact K.filter fun x => FeasibleContext total residual hidden (K.erase x) a b

omit [∀ state a b, Decidable (A.declared state a b)] in
theorem mem_contextExtremes {total residual : RunClass A source} {hidden x a b : Event}
    {K : Finset Event} :
    x ∈ contextExtremes total residual hidden K a b ↔
      x ∈ K ∧ FeasibleContext total residual hidden (K.erase x) a b := by
  classical
  simp [contextExtremes]

/-- Any collection of removable names can be removed together, by
intersection of the corresponding feasible bases. -/
theorem FeasibleContext.sdiff_extremes (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden : Event} {K S : Finset Event} {a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (feasible : FeasibleContext total residual hidden K a b)
    (selected : S ⊆ contextExtremes total residual hidden K a b) :
    FeasibleContext total residual hidden (K \ S) a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using feasible
  | @insert x S _ ih =>
    have smaller := ih ((Finset.subset_insert x S).trans selected)
    have omitted := (mem_contextExtremes.mp (selected (Finset.mem_insert_self _ _))).2
    have same : (K \ S) ∩ K.erase x = K \ insert x S := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    exact same ▸ smaller.inter inverse distinct ending omitted

theorem MinimalLostContext.feasible_sdiff_extremes (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden : Event} {K S : Finset Event} {a b : Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised)
    (selected : S ⊆ contextExtremes total residual hidden K a b) :
    FeasibleContext total residual hidden (K \ S) a b :=
  FeasibleContext.sdiff_extremes inverse distinct ending ⟨raised, loss.context⟩ selected

/-- The least feasible base for the pair containing a given set of names. -/
structure ContextClosure (total residual : RunClass A source) (hidden a b : Event)
    (selected result : Finset Event) : Prop where
  feasible : FeasibleContext total residual hidden result a b
  contains : selected ⊆ result
  least : ∀ ⦃other⦄, FeasibleContext total residual hidden other a b →
    selected ⊆ other → result ⊆ other

/-- The partial closure exists whenever a feasible upper bound exists. -/
theorem exists_context_closure (inverse : InverseCube A source)
    {total residual : RunClass A source} {hidden a b : Event} {X K : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (upper : FeasibleContext total residual hidden K a b) (included : X ⊆ K) :
    ∃ H, ContextClosure total residual hidden a b X H := by
  classical
  revert upper included
  refine Finset.strongInductionOn K ?_
  intro K ih upper included
  by_cases smaller : ∃ H, H ⊂ K ∧ FeasibleContext total residual hidden H a b ∧ X ⊆ H
  · obtain ⟨H, proper, feasible, covers⟩ := smaller
    exact ih H proper feasible covers
  · refine ⟨K, upper, included, ?_⟩
    intro other feasible covers
    have same : K ∩ other = K := by
      by_contra different
      exact smaller ⟨K ∩ other, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, different⟩, upper.inter inverse distinct ending feasible,
        Finset.subset_inter included covers⟩
    exact same ▸ Finset.inter_subset_right

/-- The seeds that close to a globally minimal lost base are exactly its
subsets containing every extreme point. The closure ranges over all feasible
supersets of the seed for that pair. -/
theorem MinimalLostContext.context_closure_iff (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden a b : Event} {X K : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised) :
    ContextClosure total residual hidden a b X K ↔
      X ⊆ K ∧ contextExtremes total residual hidden K a b ⊆ X := by
  classical
  constructor
  · intro closure
    refine ⟨closure.contains, ?_⟩
    intro x extreme
    by_contra absent
    obtain ⟨present, feasible⟩ := mem_contextExtremes.mp extreme
    have included := Finset.subset_erase.mpr ⟨closure.contains, absent⟩
    exact Finset.notMem_erase _ _ (closure.least feasible included present)
  · rintro ⟨included, extremes⟩
    have feasible : FeasibleContext total residual hidden K a b := ⟨raised, loss.context⟩
    refine ⟨feasible, included, ?_⟩
    intro other otherFeasible covers
    have same : K ∩ other = K := by
      by_contra different
      have meet := feasible.inter inverse distinct ending otherFeasible
      have proper := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, different⟩
      obtain ⟨x, inside, outside, erased⟩ := loss.exists_feasible_erase inverse distinct ending
        meet feasible proper Finset.Subset.rfl
      have extreme := mem_contextExtremes.mpr ⟨inside, erased⟩
      exact outside (Finset.mem_inter.mpr ⟨inside, covers (extremes extreme)⟩)
    exact same ▸ Finset.inter_subset_right

/-- The extreme points are the unique inclusion-minimal generating set for
the base of a globally minimal loss. -/
theorem MinimalLostContext.extremes_close (inverse : InverseCube A source)
    {total residual raised : RunClass A source} {hidden a b : Event} {K : Finset Event}
    (distinct : Distinct total) (ending : Snoc residual hidden total)
    (loss : MinimalLostContext total residual hidden K a b raised) :
    ContextClosure total residual hidden a b (contextExtremes total residual hidden K a b) K :=
  (loss.context_closure_iff inverse distinct ending).mpr
    ⟨fun _ member => (mem_contextExtremes.mp member).1, Finset.Subset.rfl⟩

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.cut_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Prefix.cut_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_minimal_lost_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_minimal_lost_context

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.safe_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.safe_prefix

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_iff_above' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_iff_above

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_append_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_append_path

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_sdiff_extremes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.feasible_sdiff_extremes

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_context_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.exists_context_closure

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.context_closure_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.context_closure_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.extremes_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.MinimalLostContext.extremes_close
