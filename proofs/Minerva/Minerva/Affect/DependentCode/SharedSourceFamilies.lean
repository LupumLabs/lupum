import Minerva.Affect.DependentCode.SharedSourceNavigation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! Linear stored schemas denote a binary family of actual dependent paths. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested

set_option backward.isDefEq.respectTransparency false

def familySeed : Seed := ⟨.two, ⟨.two, 1⟩⟩

def evenLevel (first : Bool) : Level :=
  ⟨.ordinalRoot, [.ordinalZero, .ordinalLast],
    [.emit 0 0, .emit 0 1, .empty, .captured [0], .captured [1],
      .choice 3 4, .choice 5 2],
    [⟨0, 0⟩, ⟨0, if first then 0 else 1⟩], 6⟩

def oddLevel (index : Nat) : Level :=
  ⟨.bitsAt index, [.bitsFill index false, .bitsFill index true],
    [.emit 0 0, .emit 0 1, .captured [0, 1]], [⟨0, 0⟩, ⟨0, 1⟩], 2⟩

def familyLevel (index : Nat) : Level :=
  if index % 2 = 0 then evenLevel (decide (index = 0)) else oddLevel index

def firstWord (second : Bool) : List SiteTag :=
  [.left, if second then .right else .left, .capture 0, .emit]

def familyPlan (index : Nat) : Plan := ⟨index, .call .original [index, index]⟩

def reversePlan : Plan := ⟨1, .call .swapCapturedPair [1, 1]⟩

def familyRoute (length index : Nat) : Route :=
  ⟨index, if index = 0 ∧ 2 ≤ length then
    .select 0 [⟨⟨0, firstWord false⟩, 1⟩, ⟨⟨0, firstWord true⟩, length + 1⟩] 1
    else .closed (index + 1)⟩

def F (length : Nat) : Source :=
  ⟨433, familySeed, (List.range length).map familyLevel,
    (List.range length).map familyPlan ++ [⟨length, .done⟩] ++
      if 2 ≤ length then [reversePlan] else [],
    (List.range length).map (familyRoute length), 0⟩

theorem F_levels_length (length : Nat) : (F length).levels.length = length := by simp [F]

theorem F_level_lookup (length index : Nat) (bound : index < length) :
    (F length).levels[index]? = some (familyLevel index) := by simp [F, bound]

theorem F_call_lookup (length index : Nat) (bound : index < length) :
    (F length).plans[index]? = some (familyPlan index) := by simp [F, List.getElem?_append, bound]

theorem F_done_lookup (length : Nat) :
    (F length).plans[length]? = some ⟨length, .done⟩ := by simp [F]

theorem F_reverse_lookup (length : Nat) (bound : 2 ≤ length) :
    (F length).plans[length + 1]? = some reversePlan := by simp [F, bound]

theorem F_route_lookup (length index : Nat) (bound : index < length) :
    (F length).routes[index]? = some (familyRoute length index) := by simp [F, bound]

theorem F_planAt (length index : Nat) (bound : index ≤ length) :
    (F length).planAt index index := by
  by_cases live : index < length
  · exact ⟨familyPlan index, F_call_lookup length index live, rfl⟩
  · have same : index = length := by omega
    subst index
    exact ⟨⟨length, .done⟩, F_done_lookup length, rfl⟩

private theorem lookup_bound {α : Type} (items : List α) (index : Nat) (entry : α)
    (lookup : items[index]? = some entry) : index < items.length := by
  induction items generalizing index with
  | nil => simp at lookup
  | cons first rest ih =>
      cases index with
      | zero => simp
      | succ index => simpa using Nat.succ_lt_succ (ih index (by simpa using lookup))

theorem evenLevel_valid (ctx : Context) (first : Bool) : (evenLevel first).Valid ctx := by
  constructor
  · trivial
  · intro term member
    simp only [evenLevel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  · simp [evenLevel]
  · intro index node lookup
    have bound : index < 7 := lookup_bound _ _ _ lookup
    interval_cases index <;> simp [evenLevel] at lookup <;> subst node <;>
      cases first <;> simp [evenLevel, Node.Valid]
  · intro capture member
    simp only [evenLevel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simp [evenLevel]
    · cases first <;> simp [evenLevel]

theorem oddLevel_valid (ctx : Context) (index : Nat)
    (ordinal : ctx[index]? = some ⟨.ordinal, .root⟩) : (oddLevel index).Valid ctx := by
  constructor
  · exact ordinal
  · intro term member
    simp only [oddLevel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact ⟨rfl, ordinal⟩
  · simp [oddLevel]
  · intro offset node lookup
    have bound : offset < 3 := lookup_bound _ _ _ lookup
    interval_cases offset <;> simp [oddLevel] at lookup <;> subst node <;>
      simp [oddLevel, Node.Valid]
  · intro capture member
    simp only [oddLevel, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [oddLevel]

theorem F_context_length (length index : Nat) (bound : index ≤ length) :
    ((F length).contextAt index).length = index + 1 := by
  simp [Source.contextAt, initialContext, F, Nat.min_eq_left bound]

theorem F_ordinal_lookup (length index : Nat) (bound : index < length)
    (odd : index % 2 ≠ 0) :
    ((F length).contextAt index)[index]? = some ⟨.ordinal, .root⟩ := by
  have positive : 0 < index := by omega
  have previous : index - 1 < length := by omega
  have even : (index - 1) % 2 = 0 := by omega
  have lookup := F_level_lookup length (index - 1) previous
  have same : index - 1 + 1 = index := by omega
  have step := (F length).contextAt_succ (index - 1) (familyLevel (index - 1)) lookup
  rw [same] at step
  rw [step]
  have prefixLength : ((F length).contextAt (index - 1)).length = index := by
    simpa [same] using F_context_length length (index - 1) (by omega)
  simp [prefixLength, familyLevel, even, evenLevel, Decl.field,
    Decl.family, Decl.origin]

theorem F_level_valid (length index : Nat) (bound : index < length) :
    (familyLevel index).Valid ((F length).contextAt index) := by
  by_cases even : index % 2 = 0
  · simpa [familyLevel, even] using evenLevel_valid ((F length).contextAt index) (decide (index = 0))
  · simpa [familyLevel, even] using oddLevel_valid ((F length).contextAt index) index
      (F_ordinal_lookup length index bound even)

theorem evenLevel_head (first : Bool) : Menu.Valid (evenLevel first) .headAssoc :=
  ⟨3, 4, 2, 5, rfl, rfl⟩

theorem oddLevel_swap (index : Nat) : Menu.Valid (oddLevel index) .swapCapturedPair :=
  ⟨0, 1, rfl⟩

theorem F_first_key (length : Nat) (bound : 0 < length) (second : Bool) :
    (F length).siteKeyAt 0 ⟨0, firstWord second⟩ := by
  refine ⟨familyPlan 0, familyLevel 0, .original, [0, 0],
    F_call_lookup length 0 bound, rfl, rfl, F_level_lookup length 0 bound, ?_⟩
  cases second <;> simp [familyLevel, Level.actualShape, Level.shape, Level.unfold,
    Shape.present, Shape.parse, firstWord, evenLevel]

theorem F_familyPlan_valid (length index : Nat) (bound : index < length) :
    (familyPlan index).Valid (F length) := by
  have width : (familyLevel index).emissions.length = 2 := by
    unfold familyLevel
    split <;> rfl
  refine ⟨familyLevel index, F_level_lookup length index bound, trivial, by simp [width], ?_⟩
  intro route member
  have same : route = index := by simpa using member
  subst route
  exact ⟨familyRoute length index, F_route_lookup length index bound, rfl⟩

theorem F_reversePlan_valid (length : Nat) (bound : 2 ≤ length) :
    reversePlan.Valid (F length) := by
  refine ⟨familyLevel 1, F_level_lookup length 1 (by omega), ?_, rfl, ?_⟩
  · exact oddLevel_swap 1
  · intro route member
    have same : route = 1 := by simpa using member
    subst route
    exact ⟨familyRoute length 1, F_route_lookup length 1 (by omega), rfl⟩

theorem F_familyRoute_valid (length index : Nat) (bound : index < length) :
    (familyRoute length index).Valid (F length) := by
  refine ⟨by simpa [familyRoute, F] using bound, ?_⟩
  by_cases selected : index = 0 ∧ 2 ≤ length
  · rcases selected with ⟨rfl, enough⟩
    simp only [familyRoute, true_and, if_pos enough]
    refine ⟨le_rfl, ?_, F_planAt length 1 (by omega), ?_⟩
    · simp [firstWord]
    · intro arm member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨F_first_key length (by omega) false, F_planAt length 1 (by omega)⟩
      · exact ⟨F_first_key length (by omega) true,
          ⟨reversePlan, F_reverse_lookup length enough, rfl⟩⟩
  · simpa only [familyRoute, if_neg selected] using F_planAt length (index + 1) (by omega)

theorem F_valid (length : Nat) : (F length).Valid := by
  constructor
  · simp [F, familySeed, Seed.Valid, Tri.width]
  · intro index level lookup
    have bound : index < length := by simpa [F] using lookup_bound _ _ _ lookup
    have same : level = familyLevel index := by
      exact Option.some.inj (lookup.symm.trans (F_level_lookup length index bound))
    subst level
    exact F_level_valid length index bound
  · intro plan member
    simp only [F, List.mem_append, List.mem_map, List.mem_singleton] at member
    rcases member with (⟨index, bounded, rfl⟩ | rfl) | extra
    · exact F_familyPlan_valid length index (List.mem_range.mp bounded)
    · simp [Plan.Valid, F]
    · split at extra
      · simp only [List.mem_singleton] at extra
        subst plan
        exact F_reversePlan_valid length (by assumption)
      · simp at extra
  · intro route member
    obtain ⟨index, bounded, rfl⟩ := List.mem_map.mp member
    exact F_familyRoute_valid length index (List.mem_range.mp bounded)
  · exact F_planAt length 0 (Nat.zero_le _)
  · intro nonempty
    have bound : 0 < length := by
      by_contra zero
      have same : length = 0 := by omega
      subst length
      exact nonempty rfl
    exact ⟨familyPlan 0, familyLevel 0, [0, 0], F_call_lookup length 0 bound, rfl, rfl,
      F_level_lookup length 0 bound, evenLevel_head true⟩

theorem familyLevel_cells (index : Nat) : (familyLevel index).cells ≤ 14 := by
  unfold familyLevel
  split
  · by_cases first : index = 0 <;> simp [first, evenLevel, Level.cells, Node.cells]
  · simp [oddLevel, Level.cells, Node.cells]

theorem familyRoute_cells (length index : Nat) : (familyRoute length index).cells ≤ 11 := by
  unfold familyRoute
  split <;> simp [Route.cells, firstWord]

private theorem sum_map_bound {α : Type} (items : List α) (measure : α → Nat) (bound : Nat)
    (bounded : ∀ item ∈ items, measure item ≤ bound) :
    (items.map measure).sum ≤ bound * items.length := by
  induction items with
  | nil => simp
  | cons first rest ih =>
      have head := bounded first (List.mem_cons_self)
      have tail := ih (fun item member => bounded item (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.mul_succ]
      omega

theorem F_cells (length : Nat) : (F length).cells ≤ 28 * length + 5 := by
  have levels := sum_map_bound (List.range length) (fun index => (familyLevel index).cells) 14
    (fun index _ => familyLevel_cells index)
  have routes := sum_map_bound (List.range length) (fun index => (familyRoute length index).cells) 11
    (fun index _ => familyRoute_cells length index)
  have plans := sum_map_bound (List.range length) (fun index => (familyPlan index).cells) 3
    (fun index _ => by simp [familyPlan, Plan.cells])
  simp only [List.length_range] at levels routes plans
  simp only [Source.cells, F, List.map_map, List.map_append, List.sum_append]
  split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Plan.cells, reversePlan, List.length_cons, List.length_nil, Function.comp_def]
  all_goals simp only [familyPlan, Plan.cells, List.length_cons, List.length_nil] at plans ⊢
  all_goals omega


def evenShape (first : Bool) : Shape 2 :=
  .choice (.choice (.captured [(0, .emit 0 ⟨0, by decide⟩)])
    (.captured [(0, .emit 0 ⟨if first then 0 else 1, by cases first <;> decide⟩)])) .empty

def oddShape : Shape 2 :=
  .captured [(0, .emit 0 ⟨0, by decide⟩), (0, .emit 0 ⟨1, by decide⟩)]

theorem evenLevel_shape (first : Bool) : (evenLevel first).shape = evenShape first := by
  cases first <;> rfl

theorem oddLevel_shape (index : Nat) : (oddLevel index).shape = oddShape := rfl

def forkCode (first second : Expr) : Scheduled.Code :=
  .choice (.choice (.joinCaptured [(0, .emit 0 first)])
    (.joinCaptured [(0, .emit 0 second)])) .empty

def pairCode (first second : Expr) : Scheduled.Code :=
  .joinCaptured [(0, .emit 0 first), (0, .emit 0 second)]

def forkPresented (first second : Expr) : Menu → Scheduled.Code
  | .headAssoc => (forkCode first second).reassociate
  | _ => forkCode first second

def pairPresented (first second : Expr) : Menu → Scheduled.Code
  | .swapCapturedPair => pairCode second first
  | _ => pairCode first second

theorem evenLevel_code (first : Bool) (menu : Menu) :
    (evenLevel first).actualCode menu =
      forkPresented (.ordinalZero .root)
        (if first then .ordinalZero .root else .ordinalLast .root) menu := by
  unfold Level.actualCode Level.actualShape
  rw [evenLevel_shape]
  cases first <;> cases menu <;>
    simp [evenShape, Shape.present,
      Shape.reassociate, Shape.swapPair, Shape.code, evenLevel, Term.expression,
      forkPresented, forkCode, Scheduled.Code.reassociate]

theorem oddLevel_code (index : Nat) (menu : Menu) :
    (oddLevel index).actualCode menu =
      pairPresented (.bitsFill (.pack .ordinal .root (.field index)) (.bit false))
        (.bitsFill (.pack .ordinal .root (.field index)) (.bit true)) menu := by
  unfold Level.actualCode Level.actualShape
  rw [oddLevel_shape]
  cases menu <;>
    simp [oddShape, Shape.present,
      Shape.reassociate, Shape.swapPair, Shape.code, oddLevel, Term.expression,
      pairPresented, pairCode]

def forkSiteEquiv (first second : Expr) : Scheduled.Site (forkCode first second) ≃ Bool where
  toFun site := match site with
    | .left (.left _) => false
    | .left (.right _) => true
    | .right absent => nomatch absent
  invFun bit := if bit then .left (.right (.captured 0 .emit)) else .left (.left (.captured 0 .emit))
  left_inv site := by
    cases site with
    | right absent => cases absent
    | left inner =>
        cases inner with
        | left captured | right captured =>
            cases captured with
            | captured index inner =>
                have same : index = 0 := Fin.eq_zero index
                subst index
                cases inner
                rfl
  right_inv bit := by cases bit <;> rfl

def pairSiteEquiv (first second : Expr) : Scheduled.Site (pairCode first second) ≃ Bool where
  toFun site := match site with | .captured index _ => decide (index.val = 1)
  invFun bit := if bit then .captured 1 .emit else .captured 0 .emit
  left_inv site := by
    cases site with
    | captured index inner =>
        fin_cases index <;> cases inner <;> rfl
  right_inv bit := by cases bit <;> rfl

def forkPresentedEquiv (first second : Expr) (menu : Menu) :
    Scheduled.Site (forkPresented first second menu) ≃ Bool :=
  match menu with
  | .headAssoc => (forkCode first second).reassociateSites.symm.trans (forkSiteEquiv first second)
  | .original | .swapCapturedPair => forkSiteEquiv first second

def pairPresentedEquiv (first second : Expr) (menu : Menu) :
    Scheduled.Site (pairPresented first second menu) ≃ Bool :=
  match menu with
  | .swapCapturedPair => pairSiteEquiv second first
  | .original | .headAssoc => pairSiteEquiv first second

def evenLevel_siteEquiv (first : Bool) (menu : Menu) :
    Scheduled.Site ((evenLevel first).actualCode menu) ≃ Bool :=
  (Equiv.cast (congrArg Scheduled.Site (evenLevel_code first menu))).trans
    (forkPresentedEquiv _ _ menu)

def oddLevel_siteEquiv (index : Nat) (menu : Menu) :
    Scheduled.Site ((oddLevel index).actualCode menu) ≃ Bool :=
  (Equiv.cast (congrArg Scheduled.Site (oddLevel_code index menu))).trans
    (pairPresentedEquiv _ _ menu)

def familyLevel_siteEquiv (index : Nat) (menu : Menu) :
    Scheduled.Site ((familyLevel index).actualCode menu) ≃ Bool := by
  unfold familyLevel
  split
  · exact evenLevel_siteEquiv _ menu
  · exact oddLevel_siteEquiv index menu


noncomputable def Source.binaryEquivFrom (source : Source) (valid : source.Valid)
    (branches : ∀ index menu, index < source.levels.length →
      Scheduled.Site ((source.levelRecord index).actualCode menu) ≃ Bool) :
    (fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) →
    (source.denoteFrom valid fuel index bound ctx same cursor snapshot).Token ≃ (Fin fuel → Bool)
  | 0, _, _, _, _, _, _ =>
      { toFun := fun _ index => Fin.elim0 index
        invFun := fun _ => ()
        left_inv := by intro token; cases token; rfl
        right_inv := by intro word; funext index; exact Fin.elim0 index }
  | fuel + 1, index, bound, ctx, same, cursor, snapshot => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have formed : level.Valid ctx := same ▸ valid.levels index level lookup
      let menu := (cursor.callData valid live).menu
      let tails := fun (site : Scheduled.Site (level.actualCode menu)) =>
        source.binaryEquivFrom valid branches fuel (index + 1) (by omega)
          (ctx ++ [level.declaration.field])
          (by rw [same, source.contextAt_succ index level lookup])
          (cursor.advance valid live site)
          (Nested.extendAt (level.declaration.originFormed formed.declaration)
            (level.actualFormed formed menu) snapshot site)
      exact (Equiv.sigmaEquivProdOfEquiv tails).trans
        ((Equiv.prodCongr (branches index menu live) (Equiv.refl _)).trans
          (Fin.consEquiv fun _ => Bool))

theorem F_levelRecord (length index : Nat) (bound : index < length) :
    (F length).levelRecord index = familyLevel index := by
  simp [Source.levelRecord, F_level_lookup length index bound]

noncomputable def F_binaryEquiv (length : Nat) :
    ((F length).denote (F_valid length)).Token ≃ (Fin length → Bool) := by
  have branches (index : Nat) (menu : Menu) (bound : index < (F length).levels.length) :
      Scheduled.Site (((F length).levelRecord index).actualCode menu) ≃ Bool :=
    (Equiv.cast (congrArg (fun level => Scheduled.Site (level.actualCode menu))
      (F_levelRecord length index (by simpa [F] using bound)))).trans
        (familyLevel_siteEquiv index menu)
  exact ((F length).binaryEquivFrom (F_valid length) branches (F length).levels.length 0 (by omega)
    initialContext rfl (Cursor.initial (F length) (F_valid length))
    ((F length).seed.snapshot (F_valid length).seed)).trans
      (Equiv.cast (congrArg (fun size => Fin size → Bool) (F_levels_length length)))

theorem F_token_count (length : Nat) :
    Nat.card ((F length).denote (F_valid length)).Token = 2 ^ length := by
  rw [Nat.card_congr (F_binaryEquiv length), Nat.card_fun]
  simp


private def binaryZeroEquiv : Unit ≃ (Fin 0 → Bool) where
  toFun := fun _ index => Fin.elim0 index
  invFun := fun _ => ()
  left_inv := by intro token; cases token; rfl
  right_inv := by intro word; funext index; exact Fin.elim0 index

noncomputable def Source.binaryCutEquivFrom (source : Source) (valid : source.Valid)
    (branches : ∀ index menu, index < source.levels.length →
      Scheduled.Site ((source.levelRecord index).actualCode menu) ≃ Bool) :
    (fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) → (depth : Nat) →
    ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token ≃
      (Fin (min depth fuel) → Bool)
  | 0, _, _, _, _, _, _, _ => by simpa only [Nat.min_zero, Source.denoteFrom, Supplied.take, Supplied.Token] using binaryZeroEquiv
  | _ + 1, _, _, _, _, _, _, 0 => by simpa only [Nat.zero_min, Source.denoteFrom, Supplied.take, Supplied.Token] using binaryZeroEquiv
  | fuel + 1, index, bound, ctx, same, cursor, snapshot, depth + 1 => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have formed : level.Valid ctx := same ▸ valid.levels index level lookup
      let menu := (cursor.callData valid live).menu
      let tails := fun (site : Scheduled.Site (level.actualCode menu)) =>
        source.binaryCutEquivFrom valid branches fuel (index + 1) (by omega)
          (ctx ++ [level.declaration.field])
          (by rw [same, source.contextAt_succ index level lookup])
          (cursor.advance valid live site)
          (Nested.extendAt (level.declaration.originFormed formed.declaration)
            (level.actualFormed formed menu) snapshot site) depth
      have sizes : min (depth + 1) (fuel + 1) = min depth fuel + 1 := by omega
      rw [sizes]
      exact (Equiv.sigmaEquivProdOfEquiv tails).trans
        ((Equiv.prodCongr (branches index menu live) (Equiv.refl _)).trans
          (Fin.consEquiv fun _ => Bool))

noncomputable def F_binaryCutEquiv (length depth : Nat) :
    (((F length).denote (F_valid length)).take depth).Token ≃ (Fin (min depth length) → Bool) := by
  have branches (index : Nat) (menu : Menu) (bound : index < (F length).levels.length) :
      Scheduled.Site (((F length).levelRecord index).actualCode menu) ≃ Bool :=
    (Equiv.cast (congrArg (fun level => Scheduled.Site (level.actualCode menu))
      (F_levelRecord length index (by simpa [F] using bound)))).trans
        (familyLevel_siteEquiv index menu)
  exact ((F length).binaryCutEquivFrom (F_valid length) branches (F length).levels.length 0 (by omega)
    initialContext rfl (Cursor.initial (F length) (F_valid length))
    ((F length).seed.snapshot (F_valid length).seed) depth).trans
      (Equiv.cast (congrArg (fun size => Fin (min depth size) → Bool) (F_levels_length length)))

theorem F_cut_count (length depth : Nat) :
    Nat.card (((F length).denote (F_valid length)).take depth).Token = 2 ^ min depth length := by
  rw [Nat.card_congr (F_binaryCutEquiv length depth), Nat.card_fun]
  simp


def emptyLevel (level : Level) : Level :=
  { level with nodes := [.empty], captures := [], base := 0 }

def hollowHeadLevel (level : Level) : Level :=
  { level with nodes := [.empty, .choice 0 0, .choice 1 0], captures := [], base := 2 }

def deadFamilyLevel (dead index : Nat) : Level :=
  if index = dead then
    if index = 0 then hollowHeadLevel (familyLevel index) else emptyLevel (familyLevel index)
  else familyLevel index

def deadReversePlan (dead : Nat) : Plan :=
  ⟨1, .call (if dead = 1 then .original else .swapCapturedPair) [1, 1]⟩

def deadFamilyRoute (length dead index : Nat) : Route :=
  if dead = 0 then ⟨index, .closed (index + 1)⟩ else familyRoute length index

/-- Dead head keeps the required shell; dead call one repairs its stored swap menu. -/
def D (length dead : Nat) : Source :=
  ⟨433, familySeed, (List.range length).map (deadFamilyLevel dead),
    (List.range length).map familyPlan ++ [⟨length, .done⟩] ++
      if 2 ≤ length then [deadReversePlan dead] else [],
    (List.range length).map (deadFamilyRoute length dead), 0⟩

theorem deadFamilyLevel_declaration (dead index : Nat) :
    (deadFamilyLevel dead index).declaration = (familyLevel index).declaration := by
  unfold deadFamilyLevel
  split
  · split <;> rfl
  · rfl

theorem deadFamilyLevel_emissions (dead index : Nat) :
    (deadFamilyLevel dead index).emissions = (familyLevel index).emissions := by
  unfold deadFamilyLevel
  split
  · split <;> rfl
  · rfl

theorem D_levels_length (length dead : Nat) : (D length dead).levels.length = length := by simp [D]

theorem D_level_lookup (length dead index : Nat) (bound : index < length) :
    (D length dead).levels[index]? = some (deadFamilyLevel dead index) := by simp [D, bound]

theorem D_call_lookup (length dead index : Nat) (bound : index < length) :
    (D length dead).plans[index]? = some (familyPlan index) := by
  simp [D, List.getElem?_append, bound]

theorem D_done_lookup (length dead : Nat) :
    (D length dead).plans[length]? = some ⟨length, .done⟩ := by simp [D]

theorem D_reverse_lookup (length dead : Nat) (bound : 2 ≤ length) :
    (D length dead).plans[length + 1]? = some (deadReversePlan dead) := by simp [D, bound]

theorem D_route_lookup (length dead index : Nat) (bound : index < length) :
    (D length dead).routes[index]? = some (deadFamilyRoute length dead index) := by simp [D, bound]

theorem D_planAt (length dead index : Nat) (bound : index ≤ length) :
    (D length dead).planAt index index := by
  by_cases live : index < length
  · exact ⟨familyPlan index, D_call_lookup length dead index live, rfl⟩
  · have same : index = length := by omega
    subst index
    exact ⟨⟨length, .done⟩, D_done_lookup length dead, rfl⟩

theorem D_contextAt (length dead index : Nat) :
    (D length dead).contextAt index = (F length).contextAt index := by
  have whole : (D length dead).levels.map (fun level => level.declaration.field) =
      (F length).levels.map (fun level => level.declaration.field) := by
    simp only [D, F, List.map_map]
    apply List.map_congr_left
    intro offset _
    exact congrArg Decl.field (deadFamilyLevel_declaration dead offset)
  unfold Source.contextAt
  rw [List.map_take, List.map_take, whole]

theorem emptyLevel_valid {ctx : Context} (level : Level) (valid : level.Valid ctx) :
    (emptyLevel level).Valid ctx := by
  refine ⟨valid.declaration, valid.emissions, by simp [emptyLevel], ?_, by simp [emptyLevel]⟩
  intro index node lookup
  have bound : index < 1 := lookup_bound _ _ _ lookup
  have same : index = 0 := by omega
  subst index
  simp [emptyLevel] at lookup
  subst node
  trivial

theorem hollowHeadLevel_valid {ctx : Context} (level : Level) (valid : level.Valid ctx) :
    (hollowHeadLevel level).Valid ctx := by
  refine ⟨valid.declaration, valid.emissions, by simp [hollowHeadLevel], ?_, by simp [hollowHeadLevel]⟩
  intro index node lookup
  have bound : index < 3 := lookup_bound _ _ _ lookup
  interval_cases index <;> simp [hollowHeadLevel] at lookup <;> subst node <;>
    simp [Node.Valid]

theorem hollowHeadLevel_head (level : Level) : Menu.Valid (hollowHeadLevel level) .headAssoc :=
  ⟨0, 0, 0, 1, rfl, rfl⟩

theorem D_level_valid (length dead index : Nat) (bound : index < length) :
    (deadFamilyLevel dead index).Valid ((D length dead).contextAt index) := by
  rw [D_contextAt]
  unfold deadFamilyLevel
  split
  · split
    · exact hollowHeadLevel_valid _ (F_level_valid length index bound)
    · exact emptyLevel_valid _ (F_level_valid length index bound)
  · exact F_level_valid length index bound

theorem deadFamilyRoute_owner (length dead index : Nat) :
    (deadFamilyRoute length dead index).ownerCall = index := by
  unfold deadFamilyRoute
  split <;> rfl

theorem D_familyPlan_valid (length dead index : Nat) (bound : index < length) :
    (familyPlan index).Valid (D length dead) := by
  have width : (deadFamilyLevel dead index).emissions.length = 2 := by
    rw [deadFamilyLevel_emissions]
    unfold familyLevel
    split <;> rfl
  refine ⟨deadFamilyLevel dead index, D_level_lookup length dead index bound, trivial, by simp [width], ?_⟩
  intro route member
  have same : route = index := by simpa using member
  subst route
  exact ⟨deadFamilyRoute length dead index, D_route_lookup length dead index bound,
    deadFamilyRoute_owner length dead index⟩

theorem D_reversePlan_valid (length dead : Nat) (bound : 2 ≤ length) :
    (deadReversePlan dead).Valid (D length dead) := by
  have width : (deadFamilyLevel dead 1).emissions.length = 2 := by
    rw [deadFamilyLevel_emissions]
    rfl
  refine ⟨deadFamilyLevel dead 1, D_level_lookup length dead 1 (by omega), ?_, by simp [width], ?_⟩
  · by_cases empty : dead = 1
    · simp [empty, Menu.Valid]
    · have unchanged : deadFamilyLevel dead 1 = oddLevel 1 := by
        simp [deadFamilyLevel, Ne.symm empty, familyLevel]
      simpa [deadReversePlan, empty, unchanged] using oddLevel_swap 1
  · intro route member
    have same : route = 1 := by simpa using member
    subst route
    exact ⟨deadFamilyRoute length dead 1, D_route_lookup length dead 1 (by omega),
      deadFamilyRoute_owner length dead 1⟩

theorem D_first_key (length dead : Nat) (bound : 0 < length) (live : dead ≠ 0) (second : Bool) :
    (D length dead).siteKeyAt 0 ⟨0, firstWord second⟩ := by
  refine ⟨familyPlan 0, deadFamilyLevel dead 0, .original, [0, 0],
    D_call_lookup length dead 0 bound, rfl, rfl, D_level_lookup length dead 0 bound, ?_⟩
  have unchanged : deadFamilyLevel dead 0 = evenLevel true := by
    simp [deadFamilyLevel, Ne.symm live, familyLevel]
  rw [unchanged]
  cases second <;> simp [Level.actualShape, Level.shape, Level.unfold, Shape.present,
    Shape.parse, firstWord, evenLevel]

theorem D_familyRoute_valid (length dead index : Nat) (bound : index < length) :
    (deadFamilyRoute length dead index).Valid (D length dead) := by
  by_cases empty : dead = 0
  · simp only [deadFamilyRoute, if_pos empty]
    exact ⟨by simpa [D] using bound, D_planAt length dead (index + 1) (by omega)⟩
  · simp only [deadFamilyRoute, if_neg empty]
    refine ⟨by simpa [familyRoute, D] using bound, ?_⟩
    by_cases selected : index = 0 ∧ 2 ≤ length
    · rcases selected with ⟨rfl, enough⟩
      simp only [familyRoute, true_and, if_pos enough]
      refine ⟨le_rfl, ?_, D_planAt length dead 1 (by omega), ?_⟩
      · simp [firstWord]
      · intro arm member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact ⟨D_first_key length dead (by omega) empty false,
            D_planAt length dead 1 (by omega)⟩
        · exact ⟨D_first_key length dead (by omega) empty true,
            ⟨deadReversePlan dead, D_reverse_lookup length dead enough, rfl⟩⟩
    · simpa only [familyRoute, if_neg selected] using D_planAt length dead (index + 1) (by omega)

theorem D_head (dead : Nat) : Menu.Valid (deadFamilyLevel dead 0) .headAssoc := by
  by_cases empty : dead = 0
  · subst dead
    exact hollowHeadLevel_head _
  · simpa [deadFamilyLevel, empty, Ne.symm empty, familyLevel] using evenLevel_head true

theorem D_valid (length dead : Nat) : (D length dead).Valid := by
  constructor
  · simp [D, familySeed, Seed.Valid, Tri.width]
  · intro index level lookup
    have bound : index < length := by simpa [D] using lookup_bound _ _ _ lookup
    have same : level = deadFamilyLevel dead index :=
      Option.some.inj (lookup.symm.trans (D_level_lookup length dead index bound))
    subst level
    exact D_level_valid length dead index bound
  · intro plan member
    simp only [D, List.mem_append, List.mem_map, List.mem_singleton] at member
    rcases member with (⟨index, bounded, rfl⟩ | rfl) | extra
    · exact D_familyPlan_valid length dead index (List.mem_range.mp bounded)
    · simp [Plan.Valid, D]
    · split at extra
      · simp only [List.mem_singleton] at extra
        subst plan
        exact D_reversePlan_valid length dead (by assumption)
      · simp at extra
  · intro route member
    obtain ⟨index, bounded, rfl⟩ := List.mem_map.mp member
    exact D_familyRoute_valid length dead index (List.mem_range.mp bounded)
  · exact D_planAt length dead 0 (Nat.zero_le _)
  · intro nonempty
    have bound : 0 < length := by
      by_contra zero
      have same : length = 0 := by omega
      subst length
      exact nonempty rfl
    exact ⟨familyPlan 0, deadFamilyLevel dead 0, [0, 0], D_call_lookup length dead 0 bound,
      rfl, rfl, D_level_lookup length dead 0 bound, D_head dead⟩


theorem deadFamilyLevel_cells (dead index : Nat) : (deadFamilyLevel dead index).cells ≤ 14 := by
  by_cases removed : index = dead
  · unfold deadFamilyLevel
    rw [if_pos removed]
    have width : (familyLevel index).emissions.length = 2 := by
      unfold familyLevel
      split <;> rfl
    split <;> simp [hollowHeadLevel, emptyLevel, Level.cells, Node.cells, width]
  · simpa [deadFamilyLevel, removed] using familyLevel_cells index

theorem deadFamilyRoute_cells (length dead index : Nat) : (deadFamilyRoute length dead index).cells ≤ 11 := by
  unfold deadFamilyRoute
  split
  · simp [Route.cells]
  · exact familyRoute_cells length index

theorem D_cells (length dead : Nat) : (D length dead).cells ≤ 28 * length + 5 := by
  have levels := sum_map_bound (List.range length) (fun index => (deadFamilyLevel dead index).cells) 14
    (fun index _ => deadFamilyLevel_cells dead index)
  have routes := sum_map_bound (List.range length) (fun index => (deadFamilyRoute length dead index).cells) 11
    (fun index _ => deadFamilyRoute_cells length dead index)
  have plans := sum_map_bound (List.range length) (fun index => (familyPlan index).cells) 3
    (fun index _ => by simp [familyPlan, Plan.cells])
  simp only [List.length_range] at levels routes plans
  simp only [Source.cells, D, List.map_map, List.map_append, List.sum_append]
  split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Plan.cells, deadReversePlan, List.length_cons, List.length_nil, Function.comp_def]
  all_goals simp only [familyPlan, Plan.cells, List.length_cons, List.length_nil] at plans ⊢
  all_goals omega


theorem D_levelRecord (length dead index : Nat) (bound : index < length) :
    (D length dead).levelRecord index = deadFamilyLevel dead index := by
  simp [Source.levelRecord, D_level_lookup length dead index bound]

theorem emptyLevel_shape (level : Level) : (emptyLevel level).shape = .empty := rfl

theorem hollowHeadLevel_shape (level : Level) :
    (hollowHeadLevel level).shape = .choice (.choice .empty .empty) .empty := rfl

theorem emptyLevel_noSite (level : Level) (menu : Menu) :
    IsEmpty (Scheduled.Site ((emptyLevel level).actualCode menu)) := by
  have raw : (emptyLevel level).actualCode menu = .empty := by
    unfold Level.actualCode Level.actualShape
    rw [emptyLevel_shape]
    cases menu <;> simp [Shape.present, Shape.reassociate, Shape.swapPair, Shape.code]
  rw [raw]
  exact ⟨fun site => nomatch site⟩

theorem hollowHeadLevel_noSite (level : Level) (menu : Menu) :
    IsEmpty (Scheduled.Site ((hollowHeadLevel level).actualCode menu)) := by
  unfold Level.actualCode Level.actualShape
  rw [hollowHeadLevel_shape]
  cases menu <;> simp only [Shape.present, Shape.reassociate, Shape.swapPair, Shape.code]
  all_goals refine ⟨?_⟩
  all_goals intro site
  all_goals cases site <;> rename_i inner
  all_goals cases inner <;> rename_i absent
  all_goals cases absent

theorem D_noSite (length dead : Nat) (bound : dead < length) (menu : Menu) :
    IsEmpty (Scheduled.Site (((D length dead).levelRecord dead).actualCode menu)) := by
  rw [D_levelRecord length dead dead bound]
  unfold deadFamilyLevel
  rw [if_pos rfl]
  split
  · exact hollowHeadLevel_noSite _ menu
  · exact emptyLevel_noSite _ menu

theorem Source.noCutPastFrom (source : Source) (valid : source.Valid) (dead : Nat)
    (empty : ∀ menu, IsEmpty (Scheduled.Site ((source.levelRecord dead).actualCode menu))) :
    (fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) →
    (depth : Nat) → index ≤ dead → dead < index + fuel → dead - index < depth →
    IsEmpty (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token)
  | 0, _, _, _, _, _, _, _, _, inside, _ => by omega
  | _ + 1, _, _, _, _, _, _, 0, _, _, past => by omega
  | fuel + 1, index, bound, ctx, same, cursor, snapshot, depth + 1, before, inside, past => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have formed : level.Valid ctx := same ▸ valid.levels index level lookup
      let menu := (cursor.callData valid live).menu
      refine ⟨?_⟩
      intro token
      by_cases current : index = dead
      · subst index
        exact (empty menu).false token.1
      · have nextEmpty := source.noCutPastFrom valid dead empty fuel (index + 1) (by omega)
          (ctx ++ [level.declaration.field])
          (by rw [same, source.contextAt_succ index level lookup])
          (cursor.advance valid live token.1)
          (Nested.extendAt (level.declaration.originFormed formed.declaration)
            (level.actualFormed formed menu) snapshot token.1)
          depth (by omega) (by omega) (by omega)
        exact nextEmpty.false token.2

theorem D_cut_empty (length dead depth : Nat) (bound : dead < length) (past : dead < depth) :
    IsEmpty ((((D length dead).denote (D_valid length dead)).take depth).Token) := by
  exact (D length dead).noCutPastFrom (D_valid length dead) dead (D_noSite length dead bound)
    (D length dead).levels.length 0 (by omega) initialContext rfl
    (Cursor.initial (D length dead) (D_valid length dead))
    ((D length dead).seed.snapshot (D_valid length dead).seed)
    depth (Nat.zero_le _) (by simpa [D] using bound) (by simpa using past)

theorem D_token_empty (length dead : Nat) (bound : dead < length) :
    IsEmpty (((D length dead).denote (D_valid length dead)).Token) := by
  refine ⟨fun token => ?_⟩
  exact (D_cut_empty length dead length bound bound).false
    (((D length dead).denote (D_valid length dead)).cut length token)

noncomputable def Source.binaryCutBeforeFrom (source : Source) (valid : source.Valid) (ceiling : Nat)
    (branches : ∀ index menu, index < source.levels.length → index < ceiling →
      Scheduled.Site ((source.levelRecord index).actualCode menu) ≃ Bool) :
    (fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) →
    (depth : Nat) → index + depth ≤ ceiling →
    ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token ≃
      (Fin (min depth fuel) → Bool)
  | 0, _, _, _, _, _, _, _, _ => by
      simpa only [Nat.min_zero, Source.denoteFrom, Supplied.take, Supplied.Token] using binaryZeroEquiv
  | _ + 1, _, _, _, _, _, _, 0, _ => by
      simpa only [Nat.zero_min, Source.denoteFrom, Supplied.take, Supplied.Token] using binaryZeroEquiv
  | fuel + 1, index, bound, ctx, same, cursor, snapshot, depth + 1, limited => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have formed : level.Valid ctx := same ▸ valid.levels index level lookup
      let menu := (cursor.callData valid live).menu
      let tails := fun (site : Scheduled.Site (level.actualCode menu)) =>
        source.binaryCutBeforeFrom valid ceiling branches fuel (index + 1) (by omega)
          (ctx ++ [level.declaration.field])
          (by rw [same, source.contextAt_succ index level lookup])
          (cursor.advance valid live site)
          (Nested.extendAt (level.declaration.originFormed formed.declaration)
            (level.actualFormed formed menu) snapshot site) depth (by omega)
      have sizes : min (depth + 1) (fuel + 1) = min depth fuel + 1 := by omega
      rw [sizes]
      exact (Equiv.sigmaEquivProdOfEquiv tails).trans
        ((Equiv.prodCongr (branches index menu live (by omega)) (Equiv.refl _)).trans
          (Fin.consEquiv fun _ => Bool))

noncomputable def D_liveCutEquiv (length dead depth : Nat) (live : depth ≤ dead) :
    (((D length dead).denote (D_valid length dead)).take depth).Token ≃
      (Fin (min depth length) → Bool) := by
  have branches (index : Nat) (menu : Menu) (bound : index < (D length dead).levels.length)
      (before : index < dead) :
      Scheduled.Site (((D length dead).levelRecord index).actualCode menu) ≃ Bool := by
    have same : (D length dead).levelRecord index = familyLevel index := by
      rw [D_levelRecord length dead index (by simpa [D] using bound)]
      simp [deadFamilyLevel, Nat.ne_of_lt before]
    exact (Equiv.cast (congrArg (fun level => Scheduled.Site (level.actualCode menu)) same)).trans
      (familyLevel_siteEquiv index menu)
  exact ((D length dead).binaryCutBeforeFrom (D_valid length dead) dead branches
    (D length dead).levels.length 0 (by omega) initialContext rfl
    (Cursor.initial (D length dead) (D_valid length dead))
    ((D length dead).seed.snapshot (D_valid length dead).seed) depth (by simpa using live)).trans
      (Equiv.cast (congrArg (fun size => Fin (min depth size) → Bool) (D_levels_length length dead)))

theorem D_liveCut_nonempty (length dead depth : Nat) (live : depth ≤ dead) :
    Nonempty ((((D length dead).denote (D_valid length dead)).take depth).Token) :=
  ⟨(D_liveCutEquiv length dead depth live).symm (fun _ => false)⟩


end Minerva.Affect.DependentCode.SharedSource

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familySeed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familySeed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.firstWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.firstWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyPlan

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reversePlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reversePlan

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyRoute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyRoute

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_levels_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_levels_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_level_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_level_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_call_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_call_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_done_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_done_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_reverse_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_reverse_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_route_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_route_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_planAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_planAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_context_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_context_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_ordinal_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_ordinal_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_level_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_level_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel_head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel_head

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel_swap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel_swap

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_first_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_first_key

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_familyPlan_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_familyPlan_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_reversePlan_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_reversePlan_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_familyRoute_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_familyRoute_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyLevel_cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyLevel_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyRoute_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyRoute_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenShape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenShape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddShape' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddShape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel_shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel_shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.forkCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.forkCode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.pairCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.pairCode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.forkPresented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.forkPresented

/-- info: 'Minerva.Affect.DependentCode.SharedSource.pairPresented' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.pairPresented

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel_code

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel_code

/-- info: 'Minerva.Affect.DependentCode.SharedSource.forkSiteEquiv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.forkSiteEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.pairSiteEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.pairSiteEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.forkPresentedEquiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.forkPresentedEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.pairPresentedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.pairPresentedEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.evenLevel_siteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.evenLevel_siteEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.oddLevel_siteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.oddLevel_siteEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.familyLevel_siteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.familyLevel_siteEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.binaryEquivFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.binaryEquivFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_levelRecord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_levelRecord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_binaryEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_binaryEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_token_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_token_count

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.binaryCutEquivFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.binaryCutEquivFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_binaryCutEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_binaryCutEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.F_cut_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.F_cut_count

/-- info: 'Minerva.Affect.DependentCode.SharedSource.emptyLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.emptyLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadReversePlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadReversePlan

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_declaration' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_declaration

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_emissions' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_emissions

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_levels_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_levels_length

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_level_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_level_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_call_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_call_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_done_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_done_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_reverse_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_reverse_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_route_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_route_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_planAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_planAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_contextAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_contextAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.emptyLevel_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.emptyLevel_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_head

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_level_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_level_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute_owner' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute_owner

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_familyPlan_valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_familyPlan_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_reversePlan_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_reversePlan_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_first_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_first_key

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_familyRoute_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_familyRoute_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_head' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_head

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_cells' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyLevel_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.deadFamilyRoute_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_cells

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_levelRecord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_levelRecord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.emptyLevel_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.emptyLevel_shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_shape

/-- info: 'Minerva.Affect.DependentCode.SharedSource.emptyLevel_noSite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.emptyLevel_noSite

/-- info: 'Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_noSite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.hollowHeadLevel_noSite

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_noSite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_noSite

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.noCutPastFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.noCutPastFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_cut_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_cut_empty

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_token_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_token_empty

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.binaryCutBeforeFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.binaryCutBeforeFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_liveCutEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_liveCutEquiv

/-- info: 'Minerva.Affect.DependentCode.SharedSource.D_liveCut_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.D_liveCut_nonempty
