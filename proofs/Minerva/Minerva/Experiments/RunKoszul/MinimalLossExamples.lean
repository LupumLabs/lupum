import Minerva.Experiments.RunKoszul.MinimalLoss
import Mathlib.Data.ZMod.Basic

/-!
# A sharp seven-occurrence minimal loss

Five visible unit translations and a visible identity precede the hidden
unit translation. Distinct pairs are declared at residues zero through four.
Every losing context requires four generating names, even when the pair and
the context may be chosen together.
-/

namespace Minerva.Experiments.RunKoszul.MinimalLossExamples

open EndingCells EndingCells.LiveHiding

abbrev State := ZMod 6
abbrev Event := Fin 7

def marker : Event := 5
def hidden : Event := 6

private def increment (event : Event) : Nat := if event = marker then 0 else 1

def weight (event : Event) : State := increment event

private def declares (state : State) (a b : Event) : Prop := a ≠ b ∧ state ≠ 5

/-- The visible marker is the identity, and the other six letters add one. -/
def automaton : Automaton State Event where
  step state event := some (state + weight event)
  declared := declares
  symmetric := fun h => ⟨h.1.symm, h.2⟩
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    intro state a b _
    refine ⟨state + weight a + weight b, rfl, ?_⟩
    change some (state + weight b + weight a) = some (state + weight a + weight b)
    rw [add_right_comm state (weight b) (weight a)]

instance declarationDecision (state : State) (a b : Event) :
    Decidable (automaton.declared state a b) := by
  change Decidable (a ≠ b ∧ state ≠ 5)
  infer_instance

/-- If the middle event has unit weight, an outer event has the same weight.
The required shifted declaration follows from that outer face. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro a middle b upper
  obtain ⟨outer, ⟨afterA, stepA, shiftA⟩, ⟨afterB, stepB, shiftB⟩⟩ := upper
  change some (state + weight a) = some afterA at stepA
  change some (state + weight b) = some afterB at stepB
  cases Option.some.inj stepA
  cases Option.some.inj stepB
  refine ⟨⟨shiftB.1, outer.2⟩, ⟨shiftA.1, outer.2⟩, state + weight middle, rfl, outer.1, ?_⟩
  change state + weight middle ≠ 5
  by_cases middleIsMarker : middle = marker
  · simpa [middleIsMarker, weight, increment] using outer.2
  · by_cases aIsMarker : a = marker
    · have bUnit : b ≠ marker := fun same => outer.1 (aIsMarker.trans same.symm)
      simpa [weight, increment, middleIsMarker, bUnit] using shiftB.2
    · simpa [weight, increment, middleIsMarker, aIsMarker] using shiftA.2

theorem inverse : InverseCube automaton 0 := fun run => inverse_at run.target

private def unitCount (word : List Event) : Nat :=
  (word.filter fun event => decide (event ≠ marker)).length

private theorem unitCount_cons (x : Event) (word : List Event) :
    unitCount (x :: word) = increment x + unitCount word := by
  by_cases same : x = marker <;> simp [unitCount, increment, same, Nat.add_comm]

private theorem unitCount_append (left right : List Event) :
    unitCount (left ++ right) = unitCount left + unitCount right := by
  simp [unitCount]

private theorem unitCount_perm {left right : List Event} (order : List.Perm left right) :
    unitCount left = unitCount right := (order.filter _).length_eq

private theorem unitCount_card {word : List Event} (named : word.Nodup) :
    unitCount word = (word.toFinset.erase marker).card := by
  have names : (word.filter fun x => decide (x ≠ marker)).toFinset = word.toFinset.erase marker := by
    ext x
    simp [and_comm]
  rw [← names, List.toFinset_card_of_nodup (named.filter _)]
  rfl

private theorem execute_word (state : State) (word : List Event) :
    automaton.execute state word = some (state + (unitCount word : State)) := by
  induction word generalizing state with
  | nil => simp [Automaton.execute, unitCount]
  | cons x rest ih =>
    change automaton.execute (state + weight x) rest = some (state + (unitCount (x :: rest) : State))
    simpa only [unitCount_cons, Nat.cast_add, weight, add_assoc] using ih (state + weight x)

private def runOf (word : List Event) : Run automaton 0 :=
  ⟨word, unitCount word, by simpa using execute_word 0 word⟩

theorem all_states_reachable (state : State) : ∃ run : Run automaton 0, run.target = state := by
  have count (n : Nat) : unitCount (List.replicate n (0 : Event)) = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, unitCount_cons, increment, marker, ih, Nat.add_comm]
  refine ⟨runOf (List.replicate state.val 0), ?_⟩
  change (unitCount (List.replicate state.val 0) : State) = state
  rw [count, ZMod.natCast_zmod_val]

private theorem declared_of_short {a b : Event} (different : a ≠ b) {word : List Event}
    (bound : unitCount word ≤ 4) : automaton.declared (runOf word).target a b := by
  refine ⟨different, ?_⟩
  change (unitCount word : State) ≠ 5
  intro equal
  have values := congrArg ZMod.val equal
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at values
  change unitCount word = 5 at values
  omega

/-- At most five unit letters in the varying prefix permit every adjacent
exchange in that prefix. A fixed suffix may remain after the exchanges. -/
private theorem permutation_flips {left right : List Event} (order : List.Perm left right)
    (before after : List Event) (named : (before ++ left).Nodup)
    (bound : unitCount (before ++ left) ≤ 5) :
    Flips automaton 0 (runOf ((before ++ left) ++ after)) (runOf ((before ++ right) ++ after)) := by
  induction order generalizing before with
  | nil => exact .refl
  | cons x order ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (before ++ [x]) (by simpa [List.append_assoc] using named)
        (by simpa [List.append_assoc] using bound)
  | swap x y rest =>
    have different : y ≠ x := fun same =>
      (List.nodup_cons.mp (List.nodup_append.mp named).2.1).1 (by simp [same])
    have positive : 1 ≤ increment y + increment x := by
      by_cases yZero : y = marker <;> by_cases xZero : x = marker
      · exact (different (yZero.trans xZero.symm)).elim
      all_goals simp [increment, yZero, xZero]
    rw [unitCount_append, unitCount_cons, unitCount_cons] at bound
    exact .single (.swap (runOf before) y x (rest ++ after)
      (declared_of_short different (by omega))
      (by simp [runOf, List.append_assoc]) (by simp [runOf, List.append_assoc]))
  | trans first second ihFirst ihSecond =>
    have prefixOrder := first.append_left before
    exact (ihFirst before named bound).trans
      (ihSecond before (prefixOrder.nodup_iff.mp named) (unitCount_perm prefixOrder ▸ bound))

def visibleUnits : Finset Event := {0, 1, 2, 3, 4}

private def residualWord : List Event := [0, 1, 2, 3, 4, marker]

def residual : RunClass automaton 0 := RunClass.ofRun (runOf residualWord)

def total : RunClass automaton 0 := RunClass.ofRun (runOf (residualWord ++ [hidden]))

theorem ending : Snoc residual hidden total := Snoc.of_word (runOf residualWord) _ rfl

theorem distinct : Distinct total := distinct_of_word (by decide)

private theorem residual_names : occurrences residual = insert marker visibleUnits := by decide

private theorem residual_count : unitCount residualWord = 5 := by decide

private theorem residual_class {word : List Event} (named : word.Nodup)
    (names : word.toFinset = occurrences residual) : RunClass.ofRun (runOf word) = residual := by
  have order : List.Perm residualWord word := (List.perm_ext_iff_of_nodup (by decide) named).mpr
    (fun x => by rw [← List.mem_toFinset, ← List.mem_toFinset, names]; rfl)
  have path := permutation_flips order [] [] (by decide) (by decide)
  exact (RunClass.eq_iff_flips.mpr (by simpa using path)).symm

private theorem total_class {word : List Event} (same : RunClass.ofRun (runOf word) = residual) :
    RunClass.ofRun (runOf (word ++ [hidden])) = total := by
  obtain ⟨step, appended⟩ := ending.of_representative same
  have equal : (runOf word).snoc hidden total.target step = runOf (word ++ [hidden]) :=
    Run.eq_of_word rfl
  exact equal ▸ appended

private theorem nodup_split (left right : Finset Event) (apart : Disjoint left right) :
    (left.toList ++ right.toList).Nodup := by
  refine List.nodup_append.mpr ⟨left.nodup_toList, right.nodup_toList, ?_⟩
  intro x hx y hy same
  subst y
  exact (Finset.disjoint_left.mp apart (Finset.mem_toList.mp hx)) (Finset.mem_toList.mp hy)

private theorem disjoint_sdiff (left right : Finset Event) : Disjoint left (right \ left) :=
  Finset.disjoint_left.mpr fun _ inside outside => (Finset.mem_sdiff.mp outside).2 inside

private theorem residual_cut {Y : Finset Event} (included : Y ⊆ occurrences residual) :
    IsCut residual Y := by
  let rest := occurrences residual \ Y
  have named := nodup_split Y rest (disjoint_sdiff _ _)
  have names : (Y.toList ++ rest.toList).toFinset = occurrences residual := by
    rw [List.toFinset_append, Finset.toList_toFinset, Finset.toList_toFinset]
    exact Finset.union_sdiff_of_subset included
  exact ⟨runOf (Y.toList ++ rest.toList), Y.toList, rest.toList, residual_class named names,
    Y.nodup_toList, Finset.toList_toFinset _, rfl⟩

private theorem marker_not_unit : marker ∉ visibleUnits := by decide

private theorem hidden_not_unit : hidden ∉ visibleUnits := by decide

private theorem visible_card : visibleUnits.card = 5 := by decide

/-- Reserve one visible unit as the final event. First exchange it with the
hidden event at state four, then move the hidden event to the chosen base. -/
private theorem raised_cut {K : Finset Event} (included : K ⊆ visibleUnits) (bound : K.card ≤ 4) :
    IsCut total (insert hidden K) := by
  have proper : K ⊂ visibleUnits := Finset.ssubset_iff_subset_ne.mpr
    ⟨included, fun same => by rw [same, visible_card] at bound; omega⟩
  obtain ⟨spare, spareIn, spareOut⟩ := Finset.exists_of_ssubset proper
  have kept : K ⊆ visibleUnits.erase spare := Finset.subset_erase.mpr ⟨included, spareOut⟩
  let rest := (visibleUnits.erase spare \ K).toList
  have unitsNamed : (K.toList ++ rest).Nodup := nodup_split _ _ (disjoint_sdiff _ _)
  have unitsNames : (K.toList ++ rest).toFinset = visibleUnits.erase spare := by
    rw [List.toFinset_append, Finset.toList_toFinset]
    change K ∪ (visibleUnits.erase spare \ K).toList.toFinset = _
    rw [Finset.toList_toFinset, Finset.union_sdiff_of_subset kept]
  have allNames : (K.toList ++ rest ++ [spare]).toFinset = visibleUnits := by
    rw [List.toFinset_append, unitsNames, show ([spare] : List Event).toFinset = {spare} by simp,
      Finset.union_comm, Finset.singleton_union, Finset.insert_erase spareIn]
  have allNamed : (K.toList ++ rest ++ [spare]).Nodup := by
    refine List.nodup_append.mpr ⟨unitsNamed, by simp, ?_⟩
    intro x hx y hy same
    have equal : x = spare := same.trans (by simpa using hy)
    have member : spare ∈ (K.toList ++ rest).toFinset := equal ▸ List.mem_toFinset.mpr hx
    rw [unitsNames] at member
    exact Finset.notMem_erase _ _ member
  let before := K.toList ++ marker :: rest
  have markerMove : (before ++ [spare]).Perm (marker :: (K.toList ++ rest ++ [spare])) :=
    (List.perm_middle (a := marker)).append_right [spare]
  have beforeNamed : (before ++ [spare]).Nodup := markerMove.nodup_iff.mpr
    (List.nodup_cons.mpr ⟨fun member => marker_not_unit (allNames ▸ List.mem_toFinset.mpr member),
      allNamed⟩)
  have beforeNames : (before ++ [spare]).toFinset = occurrences residual := by
    ext x
    rw [List.mem_toFinset, markerMove.mem_iff, List.mem_cons, ← List.mem_toFinset, allNames,
      residual_names, Finset.mem_insert]
  have spareUnit : spare ≠ marker := fun same => marker_not_unit (same ▸ spareIn)
  have count : unitCount before = 4 := by
    have five : unitCount (before ++ [spare]) = 5 := by
      rw [unitCount_card beforeNamed, beforeNames, residual_names, Finset.erase_insert marker_not_unit,
        visible_card]
    rw [unitCount_append, unitCount_cons] at five
    change unitCount before + (increment spare + 0) = 5 at five
    have one : increment spare = 1 := by simp [increment, spareUnit]
    omega
  have old := total_class (residual_class beforeNamed beforeNames)
  have different : spare ≠ hidden := fun same => hidden_not_unit (same ▸ spareIn)
  have flip : Flip automaton 0 (runOf (before ++ [spare, hidden])) (runOf (before ++ [hidden, spare])) :=
    .swap (runOf before) spare hidden [] (declared_of_short different (by omega)) rfl rfl
  have withSpareLast : RunClass.ofRun (runOf (before ++ [hidden, spare])) = total :=
    (RunClass.eq_iff_flips.mpr (.single flip)).symm.trans (by simpa [List.append_assoc] using old)
  have fresh : hidden ∉ before := by
    intro member
    have present := List.mem_toFinset.mpr (List.mem_append_left [spare] member)
    rw [beforeNames, residual_names] at present
    exact (by decide : hidden ∉ insert marker visibleUnits) present
  have withHiddenNamed : (before ++ [hidden]).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp beforeNamed).1, by simp, ?_⟩
    intro x hx y hy same
    exact fresh ((same.trans (by simpa using hy)) ▸ hx)
  have withHiddenBound : unitCount (before ++ [hidden]) ≤ 5 := by
    rw [unitCount_append, count]
    decide
  have path := permutation_flips (List.perm_append_singleton hidden (marker :: rest)) K.toList [spare]
    (by simpa [before, List.append_assoc] using withHiddenNamed)
    (by simpa [before, List.append_assoc] using withHiddenBound)
  let initial := K.toList ++ [hidden]
  let suffix := marker :: (rest ++ [spare])
  have same : RunClass.ofRun (runOf (initial ++ suffix)) = total := by
    have connected : RunClass.ofRun (runOf (before ++ [hidden, spare])) =
        RunClass.ofRun (runOf (initial ++ suffix)) :=
      RunClass.eq_iff_flips.mpr (by simpa [before, initial, suffix, List.append_assoc] using path)
    exact connected.symm.trans withSpareLast
  refine ⟨runOf (initial ++ suffix), initial, suffix, same,
    (List.nodup_append.mp (distinct (runOf (initial ++ suffix)) same)).1, ?_, rfl⟩
  simp [initial, List.toFinset_append]

private theorem feasible_of_units {K : Finset Event} {a b : Event}
    (included : K ⊆ visibleUnits) (bound : K.card ≤ 4)
    (aSeen : a ∈ occurrences residual) (bSeen : b ∈ occurrences residual)
    (different : a ≠ b) (aFresh : a ∉ K) (bFresh : b ∉ K) :
    FeasibleContext total residual hidden K a b := by
  have baseSeen : K ⊆ occurrences residual := by
    rw [residual_names]
    exact included.trans (Finset.subset_insert _ _)
  have leftSeen := Finset.insert_subset_iff.mpr ⟨aSeen, baseSeen⟩
  have rightSeen := Finset.insert_subset_iff.mpr ⟨bSeen, baseSeen⟩
  have pairSeen := Finset.insert_subset_iff.mpr ⟨bSeen, leftSeen⟩
  obtain ⟨raised, raisedPrefix, raisedNames⟩ := exists_prefix_of_cut (raised_cut included bound)
  exact ⟨raised, ⟨⟨different, aFresh, bFresh, residual_cut baseSeen, residual_cut leftSeen,
    residual_cut rightSeen, residual_cut pairSeen⟩, raisedPrefix, raisedNames⟩⟩

private theorem named_target {head : RunClass automaton 0} (named : Distinct head) :
    head.target = ((occurrences head).erase marker).card := by
  obtain ⟨run, represents⟩ := Quotient.exists_rep head
  change RunClass.ofRun run = head at represents
  subst head
  rw [occurrences_ofRun, ← unitCount_card (named run rfl)]
  exact (congrArg Run.target (Run.eq_of_word (r := runOf run.word) (s := run) rfl)).symm

private theorem raised_target {K : Finset Event} {a b : Event} {raised : RunClass automaton 0}
    (context : SquareContext total residual hidden K a b raised) :
    raised.target = (↑((K.erase marker).card + 1) : State) := by
  have fresh := ((residual_cut_iff inverse distinct ending).mp context.square.base).2
  have stillFresh : hidden ∉ K.erase marker := fun member => fresh (Finset.erase_subset _ _ member)
  rw [named_target (context.raisedPrefix.distinct distinct), context.raisedNames,
    Finset.erase_insert_of_ne (by decide : hidden ≠ marker), Finset.card_insert_of_notMem stillFresh]

/-- Every loss at any retained pair has four visible units as its base.
The marker must be one of its square names. -/
theorem lost_context_shape {K : Finset Event} {a b : Event} {raised : RunClass automaton 0}
    (context : SquareContext total residual hidden K a b raised)
    (lost : ¬ automaton.declared raised.target a b) :
    K.card = 4 ∧ K ⊆ visibleUnits ∧ (a = marker ∨ b = marker) := by
  have bFresh : b ∉ insert a K := by simp [context.square.distinct.symm, context.square.rightFresh]
  have bound := Finset.card_le_card (cut_subset context.square.top)
  rw [Finset.card_insert_of_notMem bFresh, Finset.card_insert_of_notMem context.square.leftFresh,
    residual_names, Finset.card_insert_of_notMem marker_not_unit, visible_card] at bound
  have state : raised.target = 5 := by
    by_contra different
    exact lost ⟨context.square.distinct, different⟩
  have count := congrArg ZMod.val ((raised_target context).symm.trans state)
  have below := (Finset.card_erase_le (a := marker) (s := K))
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at count
  change (K.erase marker).card + 1 = 5 at count
  have markerOut : marker ∉ K := fun present => by
    have erased := Finset.card_erase_of_mem present
    omega
  have size : K.card = 4 := by
    rw [Finset.erase_eq_of_notMem markerOut] at count
    omega
  refine ⟨size, ?_, ?_⟩
  · intro x inK
    have inResidual := cut_subset context.square.base inK
    rw [residual_names, Finset.mem_insert] at inResidual
    exact inResidual.resolve_left (fun same => markerOut (same ▸ inK))
  · have face : insert b (insert a K) = occurrences residual := by
      apply Finset.eq_of_subset_of_card_le (cut_subset context.square.top)
      rw [Finset.card_insert_of_notMem bFresh, Finset.card_insert_of_notMem context.square.leftFresh,
        residual_names, Finset.card_insert_of_notMem marker_not_unit, visible_card, size]
    have markerIn : marker ∈ insert b (insert a K) := by
      rw [face, residual_names]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp markerIn with equal | member
    · exact Or.inr equal.symm
    · exact Or.inl ((Finset.mem_insert.mp member).resolve_right markerOut).symm

/-- Allowing a search to choose any losing square still requires four names:
each subset of a losing base is already feasible for its pair. -/
theorem all_lost_closures {X K : Finset Event} {a b : Event} {raised : RunClass automaton 0}
    (context : SquareContext total residual hidden K a b raised)
    (lost : ¬ automaton.declared raised.target a b)
    (closure : ContextClosure total residual hidden a b X K) : X = K ∧ X.card = 4 := by
  obtain ⟨size, units, _⟩ := lost_context_shape context lost
  have bound : X.card ≤ 4 := size ▸ Finset.card_le_card closure.contains
  have ownClosure := feasible_of_units (closure.contains.trans units) bound
    (cut_subset context.square.left (Finset.mem_insert_self _ _))
    (cut_subset context.square.right (Finset.mem_insert_self _ _)) context.square.distinct
    (fun member => context.square.leftFresh (closure.contains member))
    (fun member => context.square.rightFresh (closure.contains member))
  have same := Finset.Subset.antisymm closure.contains (closure.least ownClosure Finset.Subset.rfl)
  exact ⟨same, same.symm ▸ size⟩

def sharpBase : Finset Event := visibleUnits.erase 4

/-- The marker and the fifth visible unit realize an actual globally minimal
loss, with a generating set of size four. -/
theorem sharp_witness :
    ∃ raised, MinimalLostContext total residual hidden sharpBase 4 marker raised ∧
      ContextClosure total residual hidden 4 marker sharpBase sharpBase ∧ sharpBase.card = 4 := by
  have size : sharpBase.card = 4 := by decide
  obtain ⟨raised, context⟩ := feasible_of_units (Finset.erase_subset 4 visibleUnits) (by decide)
    (by decide : 4 ∈ occurrences residual) (by decide : marker ∈ occurrences residual)
    (by decide) (Finset.notMem_erase 4 visibleUnits) (by decide)
  have state : raised.target = 5 := (raised_target context).trans (by decide)
  have lost : ¬ automaton.declared raised.target 4 marker := fun declared => declared.2 state
  refine ⟨raised, ⟨context, lost, ?_⟩, ⟨⟨raised, context⟩, Finset.Subset.rfl, ?_⟩, size⟩
  · intro H c d localRaised proper localContext
    by_contra missing
    have smaller := Finset.card_lt_card proper
    rw [(lost_context_shape localContext missing).1, size] at smaller
    omega
  · exact fun _ _ covers => covers

theorem sharp_unsafe : ¬ Safe total residual hidden := by
  obtain ⟨_, loss, _, _⟩ := sharp_witness
  exact not_safe_of_lost_declaration inverse distinct ending loss.context loss.lost

end Minerva.Experiments.RunKoszul.MinimalLossExamples

/-- info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.inverse_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.inverse_at

/-- info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.all_states_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.all_states_reachable

/--
info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.lost_context_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.lost_context_shape

/--
info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.all_lost_closures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.all_lost_closures

/--
info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.sharp_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.sharp_witness

/--
info: 'Minerva.Experiments.RunKoszul.MinimalLossExamples.sharp_unsafe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.MinimalLossExamples.sharp_unsafe
