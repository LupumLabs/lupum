import Minerva.Affect.DependentCode.SharedSourceDenotation

/-! Menu presentations preserve release multiplicity. Actual cursors and packets
remain in the dependent source recursion. No execution cost is asserted. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

def releaseProfile (code : Scheduled.Code) : List Nat :=
  List.map Event.release (siteBank code)

theorem reassociate_releaseProfile (code : Scheduled.Code) :
    releaseProfile code.reassociate = releaseProfile code := by
  unfold releaseProfile
  rw [← code.reassociate_bank]
  simp [Bank.map, List.map_map, Function.comp_def]

theorem swapCode_releaseProfile (code : Scheduled.Code) :
    (releaseProfile (swapCode code)).Perm (releaseProfile code) := by
  cases code with
  | empty | emit _ _ | choice _ _ | gate _ _ => exact List.Perm.refl _
  | joinCaptured children =>
      cases children with
      | nil => exact List.Perm.refl _
      | cons first rest =>
          cases rest with
          | nil => exact List.Perm.refl _
          | cons second rest =>
              cases rest with
              | cons third rest => exact List.Perm.refl _
              | nil =>
                  simp only [swapCode, releaseProfile, siteBank, Scheduled.sites,
                    List.length_cons, List.length_nil, List.finRange_succ, List.finRange_zero,
                    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
                    List.map_map, Function.comp_def, List.append_nil, List.map_append,
                    Scheduled.Site.release, List.get_eq_getElem, List.getElem_cons_zero,
                    List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
                  exact List.perm_append_comm

theorem Shape.present_releaseProfile {terms : List Term} (shape : Shape terms.length) (menu : Menu) :
    (releaseProfile ((shape.present menu).code terms)).Perm
      (releaseProfile (shape.code terms)) := by
  cases menu with
  | original => exact List.Perm.refl _
  | headAssoc =>
      change (releaseProfile (shape.reassociate.code terms)).Perm _
      rw [shape.reassociate_code, reassociate_releaseProfile]
  | swapCapturedPair =>
      change (releaseProfile (shape.swapPair.code terms)).Perm _
      rw [shape.swapPair_code]
      exact swapCode_releaseProfile _

private theorem query_length_profile {A : Type} (bank : Bank A) (endpoint : Nat) :
    (bank.query endpoint).length =
      ((List.map Event.release bank).filter (fun release => decide (release ≤ endpoint))).length := by
  induction bank with
  | nil => rfl
  | cons event rest ih =>
      simp only [Bank.query] at ih
      by_cases active : event.release ≤ endpoint <;>
        simp [Bank.query, active, ih]

theorem Level.actual_releaseProfile (level : Level) (menu : Menu) :
    (releaseProfile (level.actualCode menu)).Perm (releaseProfile level.baseCode) :=
  level.shape.present_releaseProfile menu

def Level.multiplicity (level : Level) : Nat := (Scheduled.sites level.baseCode).length

def Level.activeMultiplicity (level : Level) (endpoint : Nat) : Nat :=
  ((siteBank level.baseCode).query endpoint).length

theorem Level.actual_multiplicity (level : Level) (menu : Menu) :
    (Scheduled.sites (level.actualCode menu)).length = level.multiplicity := by
  have same := (level.actual_releaseProfile menu).length_eq
  simpa [releaseProfile, siteBank, Level.multiplicity] using same

theorem Level.actual_activeMultiplicity (level : Level) (menu : Menu) (endpoint : Nat) :
    ((siteBank (level.actualCode menu)).query endpoint).length = level.activeMultiplicity endpoint := by
  rw [Level.activeMultiplicity, query_length_profile, query_length_profile]
  exact ((level.actual_releaseProfile menu).filter _).length_eq

private theorem flatMap_finRange_get {A B : Type} (items : List A) (inner : A → List B) :
    (List.finRange items.length).flatMap (fun index => inner (items.get index)) = items.flatMap inner := by
  calc
    _ = ((List.finRange items.length).map items.get).flatMap inner := (List.flatMap_map _ _ _).symm
    _ = _ := by rw [← List.ofFn_eq_map, List.ofFn_get]

private theorem releaseProfile_choice (first second : Scheduled.Code) :
    releaseProfile (.choice first second) = releaseProfile first ++ releaseProfile second := by
  simp [releaseProfile, siteBank, Scheduled.sites, List.map_map, Function.comp_def, Scheduled.Site.release]

private theorem releaseProfile_gate (release : Nat) (child : Scheduled.Code) :
    releaseProfile (.gate release child) = (releaseProfile child).map (max release) := by
  simp [releaseProfile, siteBank, Scheduled.sites, List.map_map, Function.comp_def, Scheduled.Site.release]

private theorem releaseProfile_captured (children : List (Nat × Scheduled.Code)) :
    releaseProfile (.joinCaptured children) =
      children.flatMap (fun child => (releaseProfile child.2).map (max child.1)) := by
  simp only [releaseProfile, siteBank, Scheduled.sites, List.map_flatMap, List.map_map,
    Function.comp_def, Scheduled.Site.release]
  exact flatMap_finRange_get children
    (fun child => List.map (fun site => max child.1 site.release) (Scheduled.sites child.2))

private theorem filter_max_length (releases : List Nat) (release endpoint : Nat) :
    ((releases.map (max release)).filter (fun value => decide (value ≤ endpoint))).length =
      if release ≤ endpoint then (releases.filter (fun value => decide (value ≤ endpoint))).length else 0 := by
  induction releases with
  | nil => simp
  | cons value rest ih =>
      by_cases outer : release ≤ endpoint <;> by_cases inner : value ≤ endpoint <;>
        simp [outer, inner, ih]

def Shape.multiplicity {terms : List Term} (shape : Shape terms.length) : Nat :=
  (Scheduled.sites (shape.code terms)).length

def Shape.activeMultiplicity {terms : List Term} (shape : Shape terms.length) (endpoint : Nat) : Nat :=
  ((siteBank (shape.code terms)).query endpoint).length

private theorem Shape.multiplicity_profile {terms : List Term} (shape : Shape terms.length) :
    shape.multiplicity = (releaseProfile (shape.code terms)).length := by
  simp [Shape.multiplicity, releaseProfile, siteBank]

private theorem Shape.activeMultiplicity_profile {terms : List Term} (shape : Shape terms.length)
    (endpoint : Nat) :
    shape.activeMultiplicity endpoint =
      ((releaseProfile (shape.code terms)).filter (fun release => decide (release ≤ endpoint))).length :=
  query_length_profile _ _

theorem Shape.multiplicity_empty (terms : List Term) :
    (Shape.empty : Shape terms.length).multiplicity = 0 := by
  unfold Shape.multiplicity
  rw [Shape.code.eq_1]
  simp [Scheduled.sites]

theorem Shape.multiplicity_emit {terms : List Term} (release : Nat) (slot : Fin terms.length) :
    (Shape.emit release slot).multiplicity = 1 := by
  unfold Shape.multiplicity
  rw [Shape.code.eq_2]
  simp [Scheduled.sites]

theorem Shape.multiplicity_choice {terms : List Term} (first second : Shape terms.length) :
    (Shape.choice first second).multiplicity = first.multiplicity + second.multiplicity := by
  unfold Shape.multiplicity
  rw [Shape.code.eq_3]
  simp [Scheduled.sites]

theorem Shape.multiplicity_gate {terms : List Term} (release : Nat) (child : Shape terms.length) :
    (Shape.gate release child).multiplicity = child.multiplicity := by
  unfold Shape.multiplicity
  rw [Shape.code.eq_4]
  simp [Scheduled.sites]

theorem Shape.multiplicity_captured {terms : List Term} (children : List (Nat × Shape terms.length)) :
    (Shape.captured children).multiplicity = (children.map (fun child => child.2.multiplicity)).sum := by
  rw [Shape.multiplicity_profile]
  simp only [Shape.code, releaseProfile_captured, List.flatMap_map, List.length_flatMap,
    List.length_map]
  congr 1
  apply List.map_congr_left
  intro child _
  exact child.2.multiplicity_profile.symm

theorem Shape.activeMultiplicity_empty (terms : List Term) (endpoint : Nat) :
    (Shape.empty : Shape terms.length).activeMultiplicity endpoint = 0 := by
  unfold Shape.activeMultiplicity
  rw [Shape.code.eq_1]
  simp [siteBank, Scheduled.sites, Bank.query]

theorem Shape.activeMultiplicity_emit {terms : List Term} (release : Nat) (slot : Fin terms.length)
    (endpoint : Nat) :
    (Shape.emit release slot).activeMultiplicity endpoint = if release ≤ endpoint then 1 else 0 := by
  unfold Shape.activeMultiplicity
  rw [Shape.code.eq_2]
  by_cases active : release ≤ endpoint <;>
    simp [siteBank, Scheduled.sites, Bank.query, Scheduled.Site.release, active]

theorem Shape.activeMultiplicity_choice {terms : List Term} (first second : Shape terms.length)
    (endpoint : Nat) :
    (Shape.choice first second).activeMultiplicity endpoint =
      first.activeMultiplicity endpoint + second.activeMultiplicity endpoint := by
  rw [Shape.activeMultiplicity_profile, Shape.code, releaseProfile_choice]
  simp only [List.filter_append, List.length_append]
  rw [← first.activeMultiplicity_profile, ← second.activeMultiplicity_profile]

theorem Shape.activeMultiplicity_gate {terms : List Term} (release : Nat) (child : Shape terms.length)
    (endpoint : Nat) :
    (Shape.gate release child).activeMultiplicity endpoint =
      if release ≤ endpoint then child.activeMultiplicity endpoint else 0 := by
  rw [Shape.activeMultiplicity_profile, Shape.code, releaseProfile_gate, filter_max_length,
    ← child.activeMultiplicity_profile]

theorem Shape.activeMultiplicity_captured {terms : List Term} (children : List (Nat × Shape terms.length))
    (endpoint : Nat) :
    (Shape.captured children).activeMultiplicity endpoint =
      (children.map (fun child => if child.1 ≤ endpoint then child.2.activeMultiplicity endpoint else 0)).sum := by
  rw [Shape.activeMultiplicity_profile]
  simp only [Shape.code, releaseProfile_captured, List.flatMap_map, List.filter_flatMap,
    List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro child _
  rw [filter_max_length, ← child.2.activeMultiplicity_profile]

theorem Level.multiplicity_eq_shape (level : Level) : level.multiplicity = level.shape.multiplicity := rfl

theorem Level.activeMultiplicity_eq_shape (level : Level) (endpoint : Nat) :
    level.activeMultiplicity endpoint = level.shape.activeMultiplicity endpoint := rfl

def Source.multiplicityProduct (source : Source) (index depth : Nat) : Nat :=
  ((((source.levels.drop index).take depth).map Level.multiplicity)).prod

def Source.activeProduct (source : Source) (index depth endpoint : Nat) : Nat :=
  ((((source.levels.drop index).take depth).map (fun level => level.activeMultiplicity endpoint))).prod

theorem Source.multiplicityProduct_zero (source : Source) (index : Nat) :
    source.multiplicityProduct index 0 = 1 := by simp [Source.multiplicityProduct]

theorem Source.activeProduct_zero (source : Source) (index endpoint : Nat) :
    source.activeProduct index 0 endpoint = 1 := by simp [Source.activeProduct]

theorem Source.multiplicityProduct_succ (source : Source) (index depth : Nat)
    (live : index < source.levels.length) :
    source.multiplicityProduct index (depth + 1) =
      (source.levelRecord index).multiplicity * source.multiplicityProduct (index + 1) depth := by
  unfold Source.multiplicityProduct
  rw [List.drop_eq_getElem_cons live]
  simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
  congr 1
  simp [Source.levelRecord, live]

theorem Source.activeProduct_succ (source : Source) (index depth endpoint : Nat)
    (live : index < source.levels.length) :
    source.activeProduct index (depth + 1) endpoint =
      (source.levelRecord index).activeMultiplicity endpoint * source.activeProduct (index + 1) depth endpoint := by
  unfold Source.activeProduct
  rw [List.drop_eq_getElem_cons live]
  simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
  congr 1
  simp [Source.levelRecord, live]

private theorem take_saturated {A : Type} (items : List A) (depth : Nat) :
    items.take depth = items.take (min depth items.length) := by
  by_cases within : depth ≤ items.length
  · rw [Nat.min_eq_left within]
  · have past : items.length ≤ depth := by omega
    rw [Nat.min_eq_right past, List.take_of_length_le past, List.take_length]

theorem Source.multiplicityProduct_saturated (source : Source) (index depth : Nat) :
    source.multiplicityProduct index depth =
      source.multiplicityProduct index (min depth (source.levels.length - index)) := by
  unfold Source.multiplicityProduct
  congr 2
  simpa only [List.length_drop] using take_saturated (source.levels.drop index) depth

theorem Source.activeProduct_saturated (source : Source) (index depth endpoint : Nat) :
    source.activeProduct index depth endpoint =
      source.activeProduct index (min depth (source.levels.length - index)) endpoint := by
  unfold Source.activeProduct
  congr 2
  simpa only [List.length_drop] using take_saturated (source.levels.drop index) depth

private theorem flatMap_length_uniform {A B : Type} (outer : List A) (inner : A → List B)
    (amount : Nat) (uniform : ∀ item, (inner item).length = amount) :
    (outer.flatMap inner).length = outer.length * amount := by
  induction outer with
  | nil => simp
  | cons item rest ih =>
      simp only [List.flatMap_cons, List.length_append, uniform, ih, List.length_cons, Nat.succ_mul]
      omega

private theorem query_bindSigma_length {A : Type} {B : A → Type}
    (outer : Bank A) (inner : (item : A) → Bank (B item)) (endpoint amount : Nat)
    (uniform : ∀ item, ((inner item).query endpoint).length = amount) :
    ((Bank.bindSigma outer inner).query endpoint).length = (outer.query endpoint).length * amount := by
  rw [Bank.query_bindSigma]
  apply flatMap_length_uniform
  intro item
  simpa only [List.length_map] using uniform item

private theorem bindSigma_length {A : Type} {B : A → Type}
    (outer : Bank A) (inner : (item : A) → Bank (B item)) (amount : Nat)
    (uniform : ∀ item, (inner item).length = amount) :
    (Bank.bindSigma outer inner).length = outer.length * amount := by
  simp only [Bank.bindSigma, Bank.flatten, Bank.map, List.flatMap_map]
  apply flatMap_length_uniform
  intro event
  simpa only [Bank.raiseTime, List.length_map] using uniform event.value

private theorem site_bindSigma_length (code : Scheduled.Code) {B : Scheduled.Site code → Type}
    (inner : (site : Scheduled.Site code) → Bank (B site)) (amount : Nat)
    (uniform : ∀ site, (inner site).length = amount) :
    (Bank.bindSigma (siteBank code) inner).length = (Scheduled.sites code).length * amount := by
  rw [bindSigma_length _ _ _ uniform]
  simp [siteBank]

/-- Every actual continuation has the same scalar count; its cursor and packet remain actual. -/
theorem Source.denoteFrom_active_length (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth endpoint : Nat) :
    (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).bank.query endpoint).length =
      source.activeProduct index depth endpoint := by
  induction fuel generalizing index ctx depth with
  | zero =>
      have terminal : index = source.levels.length := by omega
      simp [Source.denoteFrom, Supplied.take, Supplied.bank, Source.activeProduct, terminal, Bank.query]
  | succ fuel ih =>
      cases depth with
      | zero => simp [Supplied.take, Source.denoteFrom, Supplied.bank, Source.activeProduct, Bank.query]
      | succ depth =>
          have live : index < source.levels.length := by omega
          rw [source.activeProduct_succ index depth endpoint live]
          rw [← (source.levelRecord index).actual_activeMultiplicity (cursor.callData valid live).menu endpoint]
          apply query_bindSigma_length
          intro site
          exact ih (index + 1) (by omega) (ctx ++ [(source.levelRecord index).declaration.field]) (by
              rw [same, source.contextAt_succ index _ (source.levelRecord_lookup index live)])
            (cursor.advance valid live site) _ depth

theorem Source.denoteFrom_length (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat) :
    ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).bank.length =
      source.multiplicityProduct index depth := by
  induction fuel generalizing index ctx depth with
  | zero =>
      have terminal : index = source.levels.length := by omega
      simp [Source.denoteFrom, Supplied.take, Supplied.bank, Source.multiplicityProduct, terminal]
  | succ fuel ih =>
      cases depth with
      | zero => simp [Supplied.take, Source.denoteFrom, Supplied.bank, Source.multiplicityProduct]
      | succ depth =>
          have live : index < source.levels.length := by omega
          rw [source.multiplicityProduct_succ index depth live]
          rw [← (source.levelRecord index).actual_multiplicity (cursor.callData valid live).menu]
          apply site_bindSigma_length
          intro site
          exact ih (index + 1) (by omega) (ctx ++ [(source.levelRecord index).declaration.field]) (by
              rw [same, source.contextAt_succ index _ (source.levelRecord_lookup index live)])
            (cursor.advance valid live site) _ depth

theorem Source.denote_active_length (source : Source) (valid : source.Valid) (depth endpoint : Nat) :
    (((source.denote valid).take depth).bank.query endpoint).length = source.activeProduct 0 depth endpoint :=
  source.denoteFrom_active_length valid source.levels.length 0 (by omega) initialContext rfl
    (Cursor.initial source valid) (source.seed.snapshot valid.seed) depth endpoint

theorem Source.denote_length (source : Source) (valid : source.Valid) (depth : Nat) :
    ((source.denote valid).take depth).bank.length = source.multiplicityProduct 0 depth :=
  source.denoteFrom_length valid source.levels.length 0 (by omega) initialContext rfl
    (Cursor.initial source valid) (source.seed.snapshot valid.seed) depth

theorem Source.denoteFrom_raised_active_length (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth endpoint incoming : Nat) :
    ((Bank.raiseTime incoming
      ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).bank).query endpoint).length =
        if incoming ≤ endpoint then source.activeProduct index depth endpoint else 0 := by
  by_cases active : incoming ≤ endpoint
  · rw [Bank.query_raiseTime incoming _ endpoint active, if_pos active]
    exact source.denoteFrom_active_length valid fuel index bound ctx same cursor snapshot depth endpoint
  · rw [Bank.query_raiseTime_before incoming _ endpoint (by omega), if_neg active]
    rfl

theorem Source.denote_raised_active_length (source : Source) (valid : source.Valid)
    (depth endpoint incoming : Nat) :
    ((Bank.raiseTime incoming ((source.denote valid).take depth).bank).query endpoint).length =
      if incoming ≤ endpoint then source.activeProduct 0 depth endpoint else 0 :=
  source.denoteFrom_raised_active_length valid source.levels.length 0 (by omega) initialContext rfl
    (Cursor.initial source valid) (source.seed.snapshot valid.seed) depth endpoint incoming

end Minerva.Affect.DependentCode.SharedSource

/-- info: 'Minerva.Affect.DependentCode.SharedSource.releaseProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.releaseProfile

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociate_releaseProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociate_releaseProfile

/-- info: 'Minerva.Affect.DependentCode.SharedSource.swapCode_releaseProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.swapCode_releaseProfile

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.present_releaseProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.present_releaseProfile

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actual_releaseProfile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actual_releaseProfile

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.multiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.multiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.activeMultiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.activeMultiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actual_multiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actual_multiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actual_activeMultiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actual_activeMultiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.activeProduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.activeProduct

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_zero

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_zero

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_succ

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_succ

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_saturated' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.multiplicityProduct_saturated

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_saturated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.activeProduct_saturated

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_active_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denote_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denote_active_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denote_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denote_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_raised_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom_raised_active_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denote_raised_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denote_raised_active_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_empty

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_emit

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_choice

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_gate

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_captured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.multiplicity_captured

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_empty

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_emit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_emit

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_choice

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_gate

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_captured' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.activeMultiplicity_captured

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.multiplicity_eq_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.multiplicity_eq_shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.activeMultiplicity_eq_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.activeMultiplicity_eq_shape
