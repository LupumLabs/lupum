import Minerva.Affect.DependentCode.SharedSourceFamilies

/-! Opt-in controls for actual captures, dependent fields, and incomplete prefixes. -/

namespace Minerva.Affect.DependentCode.SharedSource.Examples

open Nested

set_option backward.isDefEq.respectTransparency false

private def parentSite (second : Bool) :
    Scheduled.Site ((evenLevel true).actualCode .original) :=
  cast (congrArg Scheduled.Site (evenLevel_code true .original).symm)
    (if second then .left (.right (.captured 0 .emit)) else .left (.left (.captured 0 .emit)))

private theorem parentSite_word (second : Bool) : siteWord (parentSite second) = firstWord second := by
  unfold parentSite
  rw [siteWord_transport (evenLevel_code true .original).symm]
  cases second <;> rfl

private theorem parentSite_slot (second : Bool) :
    ((evenLevel true).actualShape .original).slot (parentSite second) = ⟨0, by decide⟩ := by
  apply Shape.slot_eq_of_parse
  rw [parentSite_word]
  unfold Level.actualShape
  rw [evenLevel_shape]
  cases second <;> simp [Shape.present, evenShape, firstWord, Shape.parse]

theorem distinct_parent_occurrences : parentSite false ≠ parentSite true := by
  intro same
  have words := congrArg siteWord same
  rw [parentSite_word, parentSite_word] at words
  simp [firstWord] at words

theorem equal_parent_packets (snapshot : LawfulPackets initialContext) :
    Scheduled.evalSite ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
        snapshot.env () (parentSite false) =
      Scheduled.evalSite ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
        snapshot.env () (parentSite true) := by
  unfold Level.actualFormed
  rw [Shape.evalSite_slot, Shape.evalSite_slot, parentSite_slot, parentSite_slot]

theorem equal_parent_snapshots (snapshot : LawfulPackets initialContext) :
    Nested.extendAt .root
        ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
        snapshot (parentSite false) =
      Nested.extendAt .root
        ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
        snapshot (parentSite true) := by
  let formed : Scheduled.Formed initialContext .ordinal .root
      ((evenLevel true).actualCode .original) :=
    (evenLevel true).actualFormed (evenLevel_valid initialContext true) .original
  have whole := (Nested.whole_childAt (.root : Has initialContext .root (.read .tri))
      formed snapshot (parentSite false)).trans
    ((equal_parent_packets snapshot).trans
      (Nested.whole_childAt .root formed snapshot (parentSite true)).symm)
  have children : Nested.childAt (.root : Has initialContext .root (.read .tri))
      formed snapshot (parentSite false) =
      Nested.childAt (.root : Has initialContext .root (.read .tri)) formed snapshot (parentSite true) :=
    eq_of_heq (Sigma.mk.inj whole).2
  exact congrArg (Nested.extend (family := .ordinal) (.root : Has initialContext .root (.read .tri)) snapshot) children


private theorem root_record (length : Nat) (bound : 0 < length) :
    (F length).planRecord 0 (Cursor.initial (F length) (F_valid length)).plan
      (Cursor.initial (F length) (F_valid length)).position = familyPlan 0 := by
  change ((F length).plans[0]?).get _ = familyPlan 0
  simp [F_call_lookup length 0 bound]

private theorem root_menu (length : Nat) (bound : 0 < length) :
    ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
      (by simpa [F] using bound)).menu = .original := by
  have kind := ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
    (by simpa [F] using bound)).kind
  rw [root_record length bound] at kind
  exact (PlanKind.call.inj kind).1.symm

private theorem root_routes (length : Nat) (bound : 0 < length) :
    ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
      (by simpa [F] using bound)).routes = [0, 0] := by
  have kind := ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
    (by simpa [F] using bound)).kind
  rw [root_record length bound] at kind
  exact (PlanKind.call.inj kind).2.symm

private theorem root_code (length : Nat) (bound : 0 < length) :
    ((F length).levelRecord 0).actualCode
        ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
          (by simpa [F] using bound)).menu = (evenLevel true).actualCode .original := by
  rw [F_levelRecord length 0 bound, root_menu length bound]
  rfl

private def rootSite (length : Nat) (bound : 0 < length) (second : Bool) :
    Scheduled.Site (((F length).levelRecord 0).actualCode
      ((Cursor.initial (F length) (F_valid length)).callData (F_valid length)
        (by simpa [F] using bound)).menu) :=
  cast (congrArg Scheduled.Site (root_code length bound).symm) (parentSite second)

private theorem rootSite_word (length : Nat) (bound : 0 < length) (second : Bool) :
    siteWord (rootSite length bound second) = firstWord second := by
  unfold rootSite
  rw [siteWord_transport (root_code length bound).symm, parentSite_word]

private theorem root_routeId (length : Nat) (bound : 0 < length)
    (slot : Fin ((F length).levelRecord 0).emissions.length) :
    (Cursor.initial (F length) (F_valid length)).routeId (F_valid length)
      (by simpa [F] using bound) slot = 0 := by
  have width : slot.val < 2 := by
    have retained := slot.isLt
    have size : ((F length).levelRecord 0).emissions.length = 2 := by
      rw [F_levelRecord length 0 bound]
      rfl
    omega
  unfold Cursor.routeId
  simp only [root_routes length bound]
  rcases slot with ⟨index, retained⟩
  interval_cases index <;> rfl

private theorem root_route (length : Nat) (bound : 0 < length)
    (slot : Fin ((F length).levelRecord 0).emissions.length) :
    (Cursor.initial (F length) (F_valid length)).route (F_valid length)
      (by simpa [F] using bound) slot = familyRoute length 0 := by
  simp [Cursor.route, root_routeId length bound, F_route_lookup length 0 bound]

private theorem root_route_eval (length : Nat) (enough : 2 ≤ length) (second : Bool) :
    (familyRoute length 0).eval [⟨0, firstWord second⟩] = if second then length + 1 else 1 := by
  cases second <;> simp [Route.eval, familyRoute, enough, firstWord]

theorem equal_parents_retain_opposite_planIds (length : Nat) (enough : 2 ≤ length) :
    let first := (Cursor.initial (F length) (F_valid length)).advance (F_valid length)
      (by simpa [F] using (show 0 < length by omega)) (rootSite length (by omega) false)
    let second := (Cursor.initial (F length) (F_valid length)).advance (F_valid length)
      (by simpa [F] using (show 0 < length by omega)) (rootSite length (by omega) true)
    first.plan = 1 ∧ second.plan = length + 1 ∧ first.plan ≠ second.plan := by
  dsimp only
  have left : ((Cursor.initial (F length) (F_valid length)).advance (F_valid length)
      (by simpa [F] using (show 0 < length by omega)) (rootSite length (by omega) false)).plan = 1 := by
    rw [Cursor.advance_plan, root_route length (by omega)]
    simp only [Cursor.initial, List.nil_append]
    simpa [F, rootSite_word length (by omega) false] using root_route_eval length enough false
  have right : ((Cursor.initial (F length) (F_valid length)).advance (F_valid length)
      (by simpa [F] using (show 0 < length by omega)) (rootSite length (by omega) true)).plan = length + 1 := by
    rw [Cursor.advance_plan, root_route length (by omega)]
    simp only [Cursor.initial, List.nil_append]
    simpa [F, rootSite_word length (by omega) true] using root_route_eval length enough true
  exact ⟨left, right, by rw [left, right]; omega⟩

theorem retained_plans_have_opposite_menus (length : Nat) (enough : 2 ≤ length) :
    (F length).plans[1]? = some ⟨1, .call .original [1, 1]⟩ ∧
    (F length).plans[length + 1]? = some ⟨1, .call .swapCapturedPair [1, 1]⟩ :=
  ⟨F_call_lookup length 1 (by omega), F_reverse_lookup length enough⟩

private def pairSite (menu : Menu) (second : Bool) : Scheduled.Site ((oddLevel 1).actualCode menu) :=
  (oddLevel_siteEquiv 1 menu).symm second

private theorem pairSite_word (menu : Menu) (second : Bool) :
    siteWord (pairSite menu second) = [.capture (if second then 1 else 0), .emit] := by
  unfold pairSite oddLevel_siteEquiv
  simp only [Equiv.symm_trans_apply, ← Equiv.cast_symm, Equiv.cast_apply]
  rw [siteWord_transport (oddLevel_code 1 menu).symm]
  cases menu <;> cases second <;> rfl

private theorem pairSite_slot (menu : Menu) (second : Bool) :
    (((oddLevel 1).actualShape menu).slot (pairSite menu second)).val =
      if menu = .swapCapturedPair then (if second then 0 else 1) else (if second then 1 else 0) := by
  have selected : ((oddLevel 1).actualShape menu).slot (pairSite menu second) =
      ⟨if menu = .swapCapturedPair then (if second then 0 else 1) else (if second then 1 else 0),
        by cases menu <;> cases second <;> decide⟩ := by
    apply Shape.slot_eq_of_parse
    rw [pairSite_word]
    unfold Level.actualShape
    rw [oddLevel_shape]
    cases menu <;> cases second <;> simp [Shape.present, Shape.swapPair, Shape.reassociate, oddShape, Shape.parse]
  exact congrArg Fin.val selected

theorem opposite_actual_capture_slots :
    (((oddLevel 1).actualShape .original).slot (pairSite .original false)).val = 0 ∧
    (((oddLevel 1).actualShape .swapCapturedPair).slot (pairSite .swapCapturedPair false)).val = 1 := by
  constructor <;> simp [pairSite_slot]

private def seedSnapshot : LawfulPackets initialContext := familySeed.snapshot (by
  simp [familySeed, Seed.Valid, Tri.width])

private def parentContext : Context := initialContext ++ [⟨.ordinal, .root⟩]

private def parentSnapshot : LawfulPackets parentContext :=
  seedSnapshot.snoc .root (evalOperation (.ordinalZero .root) seedSnapshot.env ()) rfl

private def bitsContext : Context := parentContext ++ [⟨.bits, (.bitsAt 1 : Decl).origin⟩]

private def bitsSnapshot : LawfulPackets bitsContext :=
  let annotation := (.bitsAt 1 : Decl).originFormed (ctx := parentContext) rfl
  let value : Has parentContext
      (.bitsFill (.pack .ordinal .root (.field 1)) (.bit false))
      (.value .bits (.pack .ordinal .root (.field 1))) := .bitsFill annotation (.bit false)
  parentSnapshot.snoc annotation (evalOperation value parentSnapshot.env ()) rfl

private def widthContext : Context := bitsContext ++ [⟨.ordinal, .root⟩]

private def widthSnapshot (last : Bool) : LawfulPackets widthContext :=
  if last then bitsSnapshot.snoc .root (evalOperation (.ordinalLast .root) bitsSnapshot.env ()) rfl
  else bitsSnapshot.snoc .root (evalOperation (.ordinalZero .root) bitsSnapshot.env ()) rfl

private def widthPacket (last : Bool) : Packet .bits :=
  evalOperation (show Has widthContext (.bitsFill (.pack .ordinal .root (.field 3)) (.bit false))
    (.value .bits (.pack .ordinal .root (.field 3))) from
      .bitsFill (.pack .root (.field rfl .root)) (.bit false)) (widthSnapshot last).env ()

theorem dependent_widths_from_retained_packets :
    (widthPacket false).1.2.val + 1 = 1 ∧ (widthPacket true).1.2.val + 1 = 4 := by
  constructor <;> rfl

theorem old_seed_and_new_ordinal_are_both_retained :
    (widthSnapshot true).lookup .ordinal 0 .root rfl = familySeed.packet (by
      simp [familySeed, Seed.Valid, Tri.width]) ∧
    ((widthSnapshot true).lookup .ordinal 3 .root rfl).2.val = 3 := by
  constructor <;> rfl

private noncomputable def firstPairPacket (menu : Menu) : Packet .bits :=
  Scheduled.evalSite ((oddLevel 1).actualFormed (oddLevel_valid parentContext 1 rfl) menu)
    parentSnapshot.env () (pairSite menu false)

theorem opposite_actual_first_packets : firstPairPacket .original ≠ firstPairPacket .swapCapturedPair := by
  have first : ((oddLevel 1).actualShape .original).slot (pairSite .original false) = ⟨0, by decide⟩ := by
    apply Fin.ext
    exact pairSite_slot .original false
  have second : ((oddLevel 1).actualShape .swapCapturedPair).slot
      (pairSite .swapCapturedPair false) = ⟨1, by decide⟩ := by
    apply Fin.ext
    exact pairSite_slot .swapCapturedPair false
  unfold firstPairPacket Level.actualFormed
  rw [Shape.evalSite_slot, Shape.evalSite_slot, first, second]
  intro same
  let left : Has parentContext (.bitsFill (.pack .ordinal .root (.field 1)) (.bit false))
      (.value .bits (.pack .ordinal .root (.field 1))) :=
    .bitsFill (.pack .root (.field rfl .root)) (.bit false)
  let right : Has parentContext (.bitsFill (.pack .ordinal .root (.field 1)) (.bit true))
      (.value .bits (.pack .ordinal .root (.field 1))) :=
    .bitsFill (.pack .root (.field rfl .root)) (.bit true)
  have normalized := (eval_coherent _ left parentSnapshot.env ()).symm.trans
    (same.trans (eval_coherent _ right parentSnapshot.env ()))
  change (⟨(⟨(2 : Fin 3), (0 : Fin 4)⟩ : Packet .ordinal), fun _ => false⟩ : Packet .bits) =
    ⟨(⟨(2 : Fin 3), (0 : Fin 4)⟩ : Packet .ordinal), fun _ => true⟩ at normalized

  have bits : (fun _ : Fin 1 => false) = (fun _ : Fin 1 => true) := eq_of_heq (Sigma.mk.inj normalized).2
  have atZero := congrFun bits 0
  cases atZero

private noncomputable def liveDeadToken :
    (((D 6 4).denote (D_valid 6 4)).take 4).Token :=
  (D_liveCutEquiv 6 4 4 le_rfl).symm (fun _ => false)

theorem deep_live_cut_without_complete_descendant :
    Nonempty ((((D 6 4).denote (D_valid 6 4)).take 4).Token) ∧
    IsEmpty (((D 6 4).denote (D_valid 6 4)).Token) :=
  ⟨⟨liveDeadToken⟩, D_token_empty 6 4 (by decide)⟩

theorem live_dead_nonadjacent_restriction :
    ((D 6 4).denote (D_valid 6 4)).restrictCut 1 3 (by decide)
        (((D 6 4).denote (D_valid 6 4)).restrictCut 3 4 (by decide) liveDeadToken) =
      ((D 6 4).denote (D_valid 6 4)).restrictCut 1 4 (by decide) liveDeadToken :=
  ((D 6 4).denote (D_valid 6 4)).restrictCut_comp 1 3 4 (by decide) (by decide) liveDeadToken

theorem live_dead_head_transport_restricts :
    ((D 6 4).reassociated (D_valid 6 4)).restrictCut 1 4 (by decide)
        (((D 6 4).headTransport (D_valid 6 4)).cutEquiv 4 liveDeadToken) =
      ((D 6 4).headTransport (D_valid 6 4)).cutEquiv 1
        (((D 6 4).denote (D_valid 6 4)).restrictCut 1 4 (by decide) liveDeadToken) :=
  ((D 6 4).headTransport (D_valid 6 4)).naturality (by decide) liveDeadToken

theorem early_dead_cases_remain_admitted : (D 4 0).Valid ∧ (D 4 1).Valid :=
  ⟨D_valid 4 0, D_valid 4 1⟩

theorem early_dead_cases_have_no_full_tokens :
    IsEmpty (((D 4 0).denote (D_valid 4 0)).Token) ∧
    IsEmpty (((D 4 1).denote (D_valid 4 1)).Token) :=
  ⟨D_token_empty 4 0 (by decide), D_token_empty 4 1 (by decide)⟩

theorem exact_shared_family_counts :
    Nat.card (((F 12).denote (F_valid 12)).Token) = 4096 ∧ (F 12).cells ≤ 341 :=
  ⟨F_token_count 12, F_cells 12⟩

theorem wrong_scope_is_rejected : decodeCut ((F 4).denote (F_valid 4)) 433
    ⟨434, 0, [.stop]⟩ = none := decodeCut_scope _ _ _ (by decide)

theorem trailing_stop_data_is_rejected : decodeCut ((F 4).denote (F_valid 4)) 433
    ⟨433, 0, [.stop, .site .emit]⟩ = none := by
  simp [decodeCut, unpackWord]

theorem aliased_nodes_keep_distinct_capture_uses :
    ((evenLevel true).captures[0]?).map Capture.child = some 0 ∧
    ((evenLevel true).captures[1]?).map Capture.child = some 0 ∧
    firstWord false ≠ firstWord true := by
  refine ⟨rfl, rfl, ?_⟩
  simp [firstWord]

theorem oversized_cut_saturates
    (token : (((F 4).denote (F_valid 4)).take 100).Token) :
    tokenWord (((F 4).denote (F_valid 4)).take 4)
        (((F 4).denote (F_valid 4)).restrictCut 4 100 (by decide) token) =
      tokenWord (((F 4).denote (F_valid 4)).take 100) token :=
  restrictCut_stable_word _ 4 100 (by decide) (by decide) token

theorem gated_capture_release_uses_all_ancestors :
    (Scheduled.Site.gate (release := 7) (Scheduled.Site.captured
      (children := [(5, Scheduled.Code.emit 3 (.ordinalZero .root))]) 0 .emit)).release = 7 := rfl


end Minerva.Affect.DependentCode.SharedSource.Examples

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.distinct_parent_occurrences' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.distinct_parent_occurrences

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.equal_parent_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.equal_parent_packets

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.equal_parent_snapshots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.equal_parent_snapshots

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.equal_parents_retain_opposite_planIds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.equal_parents_retain_opposite_planIds

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.retained_plans_have_opposite_menus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.retained_plans_have_opposite_menus

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.opposite_actual_capture_slots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.opposite_actual_capture_slots

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.dependent_widths_from_retained_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.dependent_widths_from_retained_packets

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.old_seed_and_new_ordinal_are_both_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.old_seed_and_new_ordinal_are_both_retained

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.opposite_actual_first_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.opposite_actual_first_packets

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.deep_live_cut_without_complete_descendant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.deep_live_cut_without_complete_descendant

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.live_dead_nonadjacent_restriction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.live_dead_nonadjacent_restriction

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.live_dead_head_transport_restricts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.live_dead_head_transport_restricts

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.early_dead_cases_remain_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.early_dead_cases_remain_admitted

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.early_dead_cases_have_no_full_tokens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.early_dead_cases_have_no_full_tokens

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.exact_shared_family_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.exact_shared_family_counts

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.wrong_scope_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.wrong_scope_is_rejected

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.trailing_stop_data_is_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.trailing_stop_data_is_rejected

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.aliased_nodes_keep_distinct_capture_uses' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.aliased_nodes_keep_distinct_capture_uses

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.oversized_cut_saturates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.oversized_cut_saturates

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Examples.gated_capture_release_uses_all_ancestors' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Examples.gated_capture_release_uses_all_ancestors
