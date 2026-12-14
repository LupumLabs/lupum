import Kripke.Funs

/-!
# Finite assembly source kernels

Specifications over the actual generated Rust definitions. Coverage terminates
with success or the first uncovered place. Arc addition reports input overflow
before output overflow, and otherwise returns both exact sums. Place-map checking
returns the first refusal or an in-range injection with the requested width;
success supplies an embedding between finite place types. Initial binding succeeds
exactly for agreeing shared values, writes the mapped prefix and preserves its
complement. Already assigned resources survive both success and refusal. Mapped
arc accumulation gives exact separate input/output sums, preserves the complement,
and succeeds exactly when both sums fit. Its first overflow retains both rows at
the failing coordinate. These establish neither descriptor traversal nor allocation
and whole-assembler correctness.
-/

namespace Minerva.Verification.PetriAssembly
open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri.assembly

/-- Exact success or the first uncovered global place. -/
def CoverageResult (assigned : Slice Bool)
    (result : core.result.Result Unit PetriAssemblyError) : Prop :=
  match result with
  | .Ok () => ∀ i, (h : i < assigned.val.length) → assigned.val[i] = true
  | .Err (.UnboundPlace place) => ∃ h : place.val < assigned.val.length,
      assigned.val[place.val] = false ∧
      ∀ i, (hi : i < place.val) → assigned.val[i]'(by omega) = true
  | .Err _ => False

private theorem index_eq {α : Type} (row : Slice α) (place : Std.Usize)
    (h : place.val < row.val.length) :
    Slice.index_usize row place = ok row.val[place.val] := by
  obtain ⟨value, hv, rfl⟩ := spec_imp_exists (Slice.index_usize_spec row place h)
  exact hv

theorem coverage_spec (assigned : Slice Bool) :
    ∃ result, check_coverage assigned = ok result ∧ CoverageResult assigned result := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun place : Std.Usize => assigned.val.length - place.val)
    (inv := fun place => place.val ≤ assigned.val.length ∧
      ∀ i, i < place.val → (h : i < assigned.val.length) → assigned.val[i] = true)
  · intro place ⟨hplace, hprefix⟩
    unfold check_coverage_loop.body
    by_cases hlt : place.val < assigned.val.length
    · have hi : place < Slice.len assigned := by simpa using hlt
      simp only [hi, if_pos]
      rw [index_eq assigned place hlt]
      simp only [bind_tc_ok]
      cases cell : assigned.val[place.val] with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, CoverageResult]
        exact ⟨hlt, cell, fun i hi => hprefix i hi (by omega)⟩
      | true =>
        simp only [↓reduceIte]
        have bound := assigned.property
        obtain ⟨next, hn, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
        rw [hn]
        simp only [bind_tc_ok, spec_ok]
        have hv' : next.val = place.val + 1 := by simpa using hv
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi h
        by_cases he : i = place.val
        · subst i; exact cell
        · exact hprefix i (by omega) h
    · have hi : ¬place < Slice.len assigned := by simpa using hlt
      simp only [hi, if_false, spec_ok, CoverageResult]
      intro i h
      exact hprefix i (by omega) h
  · exact ⟨by simp, fun _ h => False.elim (by simp at h)⟩

theorem coverage_success_iff (assigned : Slice Bool) :
    check_coverage assigned = ok (.Ok ()) ↔
      ∀ i, (h : i < assigned.val.length) → assigned.val[i] = true := by
  obtain ⟨result, equation, specification⟩ := coverage_spec assigned
  rw [equation]
  cases result with
  | Ok value => cases value; simp_all [CoverageResult]
  | Err error =>
    simp only [ok.injEq, reduceCtorEq, false_iff]
    cases error <;> simp only [CoverageResult] at specification
    obtain ⟨h, cell, _⟩ := specification
    intro all
    have := all _ h
    simp_all

/-- Input overflow takes precedence; both exact sums are returned on success. -/
def AccumulationResult (pre post addPre addPost : Std.U64)
    (result : core.result.Result (Std.U64 × Std.U64) PetriArcSide) : Prop :=
  match result with
  | .Ok pair => pair.1.val = pre.val + addPre.val ∧
      pair.2.val = post.val + addPost.val
  | .Err .Pre => U64.max < pre.val + addPre.val
  | .Err .Post => pre.val + addPre.val ≤ U64.max ∧
      U64.max < post.val + addPost.val

theorem accumulate_spec (pre post addPre addPost : Std.U64) :
    ∃ result, accumulate pre post addPre addPost = ok result ∧
      AccumulationResult pre post addPre addPost result := by
  have hp := U64.checked_add_bv_spec pre addPre
  cases ep : U64.checked_add pre addPre with
  | none =>
    simp only [ep] at hp
    exact ⟨.Err .Pre, by simp [accumulate, ep, lift, bind_tc_ok], by
      dsimp [AccumulationResult]; scalar_tac⟩
  | some nextPre =>
    simp only [ep] at hp
    have ho := U64.checked_add_bv_spec post addPost
    cases eo : U64.checked_add post addPost with
    | none =>
      simp only [eo] at ho
      refine ⟨.Err .Post, by simp [accumulate, ep, eo, lift, bind_tc_ok], ?_⟩
      dsimp [AccumulationResult]
      have bound := nextPre.hBounds
      scalar_tac
    | some nextPost =>
      simp only [eo] at ho
      exact ⟨.Ok (nextPre, nextPost), by simp [accumulate, ep, eo, lift, bind_tc_ok], hp.2.1, ho.2.1⟩

theorem accumulate_success_iff (pre post addPre addPost nextPre nextPost : Std.U64) :
    accumulate pre post addPre addPost = ok (.Ok (nextPre, nextPost)) ↔
      nextPre.val = pre.val + addPre.val ∧ nextPost.val = post.val + addPost.val := by
  obtain ⟨result, equation, specification⟩ := accumulate_spec pre post addPre addPost
  rw [equation]
  cases result with
  | Ok pair =>
    simp only [ok.injEq, core.result.Result.Ok.injEq]
    constructor
    · rintro rfl; exact specification
    · intro h
      apply Prod.ext <;> apply UScalar.eq_of_val_eq <;>
        dsimp [AccumulationResult] at specification ⊢ <;> omega
  | Err side =>
    simp only [ok.injEq, reduceCtorEq, false_iff]
    have bp := nextPre.hBounds
    have bo := nextPost.hBounds
    cases side <;> dsimp [AccumulationResult] at specification <;> scalar_tac

/-- A total view used only to state map properties; successful indexing is proved below. -/
def placeAt (map : Slice Std.Usize) (i : ℕ) : Std.Usize :=
  map.val[i]?.getD 0#usize

private theorem placeAt_eq (map : Slice Std.Usize) (i : ℕ) (h : i < map.val.length) :
    placeAt map i = map.val[i] := by
  simp [placeAt, List.getElem?_eq_getElem h]

/-- Prefix membership is total whenever the prefix lies within the source slice. -/
theorem prefix_spec (map : Slice Std.Usize) (stop place : Std.Usize)
    (bound : stop.val ≤ map.val.length) :
    ∃ found, in_prefix map stop place = ok found ∧
      (found = true ↔ ∃ i, i < stop.val ∧ placeAt map i = place) := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun i : Std.Usize => stop.val - i.val)
    (inv := fun i => i.val ≤ stop.val ∧ ∀ j, j < i.val → placeAt map j ≠ place)
  · intro i ⟨hi, before⟩
    unfold in_prefix_loop.body
    by_cases hlt : i.val < stop.val
    · have test : i < stop := by simpa using hlt
      have inside : i.val < map.val.length := by omega
      simp only [test, if_pos]
      rw [index_eq map i inside]
      simp only [bind_tc_ok]
      by_cases equal : map.val[i.val] = place
      · simp only [equal, if_pos, spec_ok, true_iff]
        exact ⟨i.val, hlt, by rw [placeAt_eq map _ inside]; exact equal⟩
      · simp only [equal, if_false]
        have scalarBound := stop.hBounds
        obtain ⟨next, hn, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        rw [hn]
        simp only [bind_tc_ok, spec_ok]
        have hv' : next.val = i.val + 1 := by simpa using hv
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases he : j = i.val
        · subst j; simpa only [placeAt_eq map _ inside] using equal
        · exact before j (by omega)
    · have test : ¬i < stop := by simpa using hlt
      simp only [test, if_false, spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj, eq⟩
      exact before j (by omega) eq
  · exact ⟨by simp, fun _ h => False.elim (by simp at h)⟩

/-- Each admitted prefix is in range and introduces no repeated global place. -/
def MapPrefix (map : Slice Std.Usize) (places : Std.Usize) (count : ℕ) : Prop :=
  ∀ i, i < count → (placeAt map i).val < places.val ∧
    ∀ j, j < i → placeAt map j ≠ placeAt map i

/-- The exact first refusal, including width priority and range-before-duplicate priority. -/
def PlaceMapResult (component width : Std.Usize) (map : Slice Std.Usize)
    (places : Std.Usize) (result : core.result.Result Unit PetriAssemblyError) : Prop :=
  match result with
  | .Ok () => map.val.length = width.val ∧ MapPrefix map places map.val.length
  | .Err (.PlaceMap owner) => owner = component ∧ map.val.length ≠ width.val
  | .Err (.Place owner cursor) => owner = component ∧ map.val.length = width.val ∧
      cursor.val < map.val.length ∧ MapPrefix map places cursor.val ∧
      places.val ≤ (placeAt map cursor.val).val
  | .Err (.DuplicatePlace owner place) => owner = component ∧ map.val.length = width.val ∧
      ∃ cursor, cursor < map.val.length ∧ MapPrefix map places cursor ∧
        placeAt map cursor = place ∧ place.val < places.val ∧
        ∃ earlier, earlier < cursor ∧ placeAt map earlier = place
  | .Err _ => False

private theorem place_map_loop_spec (component width : Std.Usize) (map : Slice Std.Usize)
    (places : Std.Usize) (widthEq : map.val.length = width.val) :
    ∃ result, check_place_map_loop component map places 0#usize = ok result ∧
      PlaceMapResult component width map places result := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun cursor : Std.Usize => map.val.length - cursor.val)
    (inv := fun cursor => cursor.val ≤ map.val.length ∧ MapPrefix map places cursor.val)
  · intro cursor ⟨bound, before⟩
    unfold check_place_map_loop.body
    by_cases hlt : cursor.val < map.val.length
    · have test : cursor < Slice.len map := by simpa using hlt
      simp only [test, if_pos]
      rw [show Slice.index_usize map cursor = ok (placeAt map cursor.val) by
        rw [index_eq map cursor hlt, placeAt_eq map _ hlt]]
      simp only [bind_tc_ok]
      by_cases outside : places.val ≤ (placeAt map cursor.val).val
      · have test : (placeAt map cursor.val) >= places := by simpa using outside
        simp only [test, if_pos, spec_ok, PlaceMapResult]
        exact ⟨True.intro, widthEq, hlt, before, outside⟩
      · have test : ¬(placeAt map cursor.val) >= places := by simpa using outside
        simp only [test, if_false]
        obtain ⟨found, equation, membership⟩ := prefix_spec map cursor (placeAt map cursor.val) (by omega)
        rw [equation]
        simp only [bind_tc_ok]
        cases found with
        | true =>
          simp only [if_true, spec_ok, PlaceMapResult]
          exact ⟨True.intro, widthEq, cursor.val, hlt, before, rfl,
            by omega, membership.mp rfl⟩
        | false =>
          simp only [Bool.false_eq_true, if_false]
          have scalarBound := map.property
          obtain ⟨next, hn, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
          rw [hn]
          simp only [bind_tc_ok, spec_ok]
          have hv' : next.val = cursor.val + 1 := by simpa using hv
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro i hi
          by_cases he : i = cursor.val
          · subst i
            refine ⟨Nat.lt_of_not_ge outside, ?_⟩
            intro j hj equal
            have : false = true := membership.mpr ⟨j, hj, equal⟩
            contradiction
          · exact before i (by omega)
    · have test : ¬cursor < Slice.len map := by simpa using hlt
      simp only [test, if_false, spec_ok, PlaceMapResult]
      exact ⟨widthEq, fun i hi => before i (by omega)⟩
  · exact ⟨by simp, fun _ h => False.elim (by simp at h)⟩

theorem place_map_spec (component width : Std.Usize) (map : Slice Std.Usize)
    (places : Std.Usize) :
    ∃ result, check_place_map component width map places = ok result ∧
      PlaceMapResult component width map places result := by
  by_cases equal : map.val.length = width.val
  · have eq : Slice.len map = width := by apply UScalar.eq_of_val_eq; simpa using equal
    obtain ⟨result, equation, specification⟩ := place_map_loop_spec component width map places equal
    exact ⟨result, by simpa [check_place_map, eq] using equation, specification⟩
  · have ne : Slice.len map ≠ width := by intro eq; apply equal; simpa using congrArg UScalar.val eq
    exact ⟨.Err (.PlaceMap component), by simp [check_place_map, ne], rfl, equal⟩

/-- The ordinary finite-map contract needed by a typed composition interface. -/
def ValidPlaceMap (width : Std.Usize) (map : Slice Std.Usize) (places : Std.Usize) : Prop :=
  map.val.length = width.val ∧
  (∀ i : Fin map.val.length, (placeAt map i.val).val < places.val) ∧
  Function.Injective (fun i : Fin map.val.length => placeAt map i.val)

private theorem prefix_iff_injective (map : Slice Std.Usize) (places : Std.Usize) :
    MapPrefix map places map.val.length ↔
      (∀ i : Fin map.val.length, (placeAt map i.val).val < places.val) ∧
      Function.Injective (fun i : Fin map.val.length => placeAt map i.val) := by
  constructor
  · intro h
    refine ⟨fun i => (h i.val i.isLt).1, ?_⟩
    intro i j equal
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with before | after
    · exact (h j.val j.isLt).2 i.val before equal
    · exact (h i.val i.isLt).2 j.val after equal.symm
  · rintro ⟨range, injective⟩ i hi
    refine ⟨range ⟨i, hi⟩, ?_⟩
    intro j hj equal
    have eq := congrArg Fin.val (injective (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, hi⟩) equal)
    simp only at eq
    omega

theorem place_map_success_iff (component width : Std.Usize) (map : Slice Std.Usize)
    (places : Std.Usize) :
    check_place_map component width map places = ok (.Ok ()) ↔ ValidPlaceMap width map places := by
  obtain ⟨result, equation, specification⟩ := place_map_spec component width map places
  rw [equation]
  cases result with
  | Ok value =>
    cases value
    simp only [PlaceMapResult] at specification
    simp only [true_iff, ValidPlaceMap]
    exact ⟨specification.1, (prefix_iff_injective map places).mp specification.2⟩
  | Err error =>
    simp only [ok.injEq, reduceCtorEq, false_iff]
    intro valid
    have admittedPrefix := (prefix_iff_injective map places).mpr valid.2
    cases error <;> simp only [PlaceMapResult] at specification
    · exact specification.2 valid.1
    · obtain ⟨_, _, inside, _, outside⟩ := specification
      have := (admittedPrefix _ inside).1
      omega
    · obtain ⟨_, _, cursor, inside, _, eq, _, earlier, before, equal⟩ := specification
      exact (admittedPrefix cursor inside).2 earlier before (equal.trans eq.symm)

/-- A successful native check supplies an embedding of the actual local coordinates. -/
theorem place_map_embedding (component width : Std.Usize) (map : Slice Std.Usize)
    (places : Std.Usize)
    (accepted : check_place_map component width map places = ok (.Ok ())) :
    ∃ embedding : Fin map.val.length ↪ Fin places.val,
      ∀ i, (embedding i).val = (placeAt map i.val).val := by
  have valid := (place_map_success_iff component width map places).mp accepted
  refine ⟨⟨fun i => ⟨(placeAt map i.val).val, valid.2.1 i⟩, ?_⟩, fun _ => rfl⟩
  intro i j equal
  apply valid.2.2
  apply UScalar.eq_of_val_eq
  exact congrArg (fun p : Fin places.val => p.val) equal

/-- Total observations used to state the partial assembly buffer contract. -/
def cell {α : Type} (row : Slice α) (fallback : α) (i : ℕ) : α :=
  row.val[i]?.getD fallback

private theorem cell_eq {α : Type} (row : Slice α) (fallback : α) (i : ℕ)
    (h : i < row.val.length) : cell row fallback i = row.val[i] := by
  simp [cell, List.getElem?_eq_getElem h]

private theorem cell_index_eq {α : Type} (row : Slice α) (fallback : α) (i : Std.Usize)
    (h : i.val < row.val.length) : Slice.index_usize row i = ok (cell row fallback i.val) := by
  rw [index_eq row i h, cell_eq row fallback i.val h]

private theorem cell_set {α : Type} (row : Slice α) (fallback value : α) (place : Std.Usize)
    (h : place.val < row.val.length) (i : ℕ) :
    cell (row.set place value) fallback i =
      if i = place.val then value else cell row fallback i := by
  by_cases he : i = place.val
  · subst i; simp [cell, Slice.set_val_eq, h]
  · simp [cell, Slice.set_val_eq, he, Ne.symm he]

/-- A bound component must agree with values that already belong to a shared place. -/
def InitialAgreement (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool) : Prop :=
  ∀ i, i < map.val.length → cell assigned false (placeAt map i).val = true →
    cell initial 0#u64 (placeAt map i).val = cell source 0#u64 i

/-- Exact initialized image, preserved complement, and agreement of the admitted prefix. -/
structure BindingPrefix (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (current : Slice Std.U64) (flags : Slice Bool) (count : ℕ) : Prop where
  markWidth : current.val.length = initial.val.length
  flagWidth : flags.val.length = assigned.val.length
  placed : ∀ i, i < count →
    cell current 0#u64 (placeAt map i).val = cell source 0#u64 i ∧
    cell flags false (placeAt map i).val = true
  untouched : ∀ place, (∀ i, i < count → (placeAt map i).val ≠ place) →
    cell current 0#u64 place = cell initial 0#u64 place ∧
    cell flags false place = cell assigned false place
  compatible : ∀ i, i < count → cell assigned false (placeAt map i).val = true →
    cell initial 0#u64 (placeAt map i).val = cell source 0#u64 i

private theorem mapped_ne (map : Slice Std.Usize)
    (injective : Function.Injective (fun i : Fin map.val.length => placeAt map i.val))
    (i j : ℕ) (hi : i < map.val.length) (hj : j < map.val.length) (ne : i ≠ j) :
    (placeAt map i).val ≠ (placeAt map j).val := by
  intro equal
  apply ne
  exact congrArg Fin.val (injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩)
    (UScalar.eq_of_val_eq equal))

private theorem binding_advance (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (current : Slice Std.U64) (flags : Slice Bool) (cursor : ℕ)
    (valid : ValidPlaceMap (Slice.len source) map (Slice.len initial))
    (flagWidth : assigned.val.length = initial.val.length)
    (inside : cursor < map.val.length)
    (written : BindingPrefix source map initial assigned current flags cursor)
    (compatible : cell assigned false (placeAt map cursor).val = true →
      cell initial 0#u64 (placeAt map cursor).val = cell source 0#u64 cursor) :
    BindingPrefix source map initial assigned
      (current.set (placeAt map cursor) (cell source 0#u64 cursor))
      (flags.set (placeAt map cursor) true) (cursor + 1) := by
  have target : (placeAt map cursor).val < initial.val.length := by
    simpa using valid.2.1 ⟨cursor, inside⟩
  have markInside : (placeAt map cursor).val < current.val.length := by
    rw [written.markWidth]; exact target
  have flagInside : (placeAt map cursor).val < flags.val.length := by
    rw [written.flagWidth, flagWidth]; exact target
  refine ⟨by simpa using written.markWidth, by simpa using written.flagWidth, ?_, ?_, ?_⟩
  · intro i hi
    rw [cell_set current 0#u64 _ _ markInside, cell_set flags false true _ flagInside]
    by_cases equal : i = cursor
    · subst i; simp
    · have ne := mapped_ne map valid.2.2 i cursor (by omega) inside equal
      rw [if_neg ne, if_neg ne]
      exact written.placed i (by omega)
  · intro place outside
    have ne : place ≠ (placeAt map cursor).val := Ne.symm (outside cursor (by omega))
    rw [cell_set current 0#u64 _ _ markInside, cell_set flags false true _ flagInside,
      if_neg ne, if_neg ne]
    exact written.untouched place (fun i hi => outside i (by omega))
  · intro i hi
    by_cases equal : i = cursor
    · subst i; exact compatible
    · exact written.compatible i (by omega)

/-- Success binds every local place; refusal returns exactly the first conflicting prefix. -/
def BindingResult (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (result : core.result.Result Unit PetriAssemblyError × Slice Std.U64 × Slice Bool) : Prop :=
  match result.1 with
  | .Ok () => BindingPrefix source map initial assigned result.2.1 result.2.2 map.val.length
  | .Err (.Initial place) => ∃ cursor, cursor < map.val.length ∧
      BindingPrefix source map initial assigned result.2.1 result.2.2 cursor ∧
      placeAt map cursor = place ∧ cell assigned false place.val = true ∧
      cell initial 0#u64 place.val ≠ cell source 0#u64 cursor
  | .Err _ => False

theorem bind_initial_spec (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (valid : ValidPlaceMap (Slice.len source) map (Slice.len initial))
    (flagWidth : assigned.val.length = initial.val.length) :
    ∃ result, bind_initial source map initial assigned = ok result ∧
      BindingResult source map initial assigned result := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun state : Slice Std.U64 × Slice Bool × Std.Usize => map.val.length - state.2.2.val)
    (inv := fun state => state.2.2.val ≤ map.val.length ∧
      BindingPrefix source map initial assigned state.1 state.2.1 state.2.2.val)
  · rintro ⟨current, flags, cursor⟩ ⟨bound, written⟩
    dsimp only at bound written
    unfold bind_initial_loop.body
    by_cases inside : cursor.val < map.val.length
    · have test : cursor < Slice.len map := by simpa using inside
      have sourceWidth : map.val.length = source.val.length := by simpa using valid.1
      have sourceInside : cursor.val < source.val.length := by omega
      have target : (placeAt map cursor.val).val < initial.val.length := by
        simpa using valid.2.1 ⟨cursor.val, inside⟩
      have markInside : (placeAt map cursor.val).val < current.val.length := by
        rw [written.markWidth]; exact target
      have flagInside : (placeAt map cursor.val).val < flags.val.length := by
        rw [written.flagWidth, flagWidth]; exact target
      have fresh := written.untouched (placeAt map cursor.val).val (fun i hi =>
        mapped_ne map valid.2.2 i cursor.val (by omega) inside (by omega))
      obtain ⟨_, markUpdate, rfl⟩ := spec_imp_exists
        (Slice.update_spec current (placeAt map cursor.val) (cell source 0#u64 cursor.val) markInside)
      obtain ⟨_, flagUpdate, rfl⟩ := spec_imp_exists
        (Slice.update_spec flags (placeAt map cursor.val) true flagInside)
      have scalarBound := map.property
      obtain ⟨next, advance, nextVal⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
      have nextEq : next.val = cursor.val + 1 := by simpa using nextVal
      have step (compatible : cell assigned false (placeAt map cursor.val).val = true →
          cell initial 0#u64 (placeAt map cursor.val).val = cell source 0#u64 cursor.val) :
          (next.val ≤ map.val.length ∧ BindingPrefix source map initial assigned
            (current.set (placeAt map cursor.val) (cell source 0#u64 cursor.val))
            (flags.set (placeAt map cursor.val) true) next.val) ∧
          map.val.length - next.val < map.val.length - cursor.val := by
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [nextEq]
        exact binding_advance source map initial assigned current flags cursor.val valid flagWidth inside written compatible
      simp only [test, if_pos]
      rw [show Slice.index_usize map cursor = ok (placeAt map cursor.val) by
        rw [index_eq map cursor inside, placeAt_eq map _ inside]]
      simp only [bind_tc_ok]
      erw [cell_index_eq source 0#u64 cursor sourceInside]
      simp only [bind_tc_ok]
      erw [cell_index_eq flags false (placeAt map cursor.val) flagInside]
      simp only [bind_tc_ok]
      cases flag : cell flags false (placeAt map cursor.val).val with
      | false =>
        simp only [Bool.false_eq_true, if_false]
        rw [markUpdate]
        simp only [bind_tc_ok]
        rw [flagUpdate]
        simp only [bind_tc_ok]
        rw [advance]
        simp only [bind_tc_ok, spec_ok]
        apply step
        intro assignedHere
        rw [← fresh.2, flag] at assignedHere
        contradiction
      | true =>
        simp only [if_true]
        erw [cell_index_eq current 0#u64 (placeAt map cursor.val) markInside]
        simp only [bind_tc_ok]
        by_cases equal : cell current 0#u64 (placeAt map cursor.val).val = cell source 0#u64 cursor.val
        · simp only [equal, bne_self_eq_false, Bool.false_eq_true, if_false]
          rw [markUpdate]
          simp only [bind_tc_ok]
          rw [flagUpdate]
          simp only [bind_tc_ok]
          rw [advance]
          simp only [bind_tc_ok, spec_ok]
          exact step (fun _ => fresh.1.symm.trans equal)
        · have test : (cell current 0#u64 (placeAt map cursor.val).val != cell source 0#u64 cursor.val) = true := by
            simpa using equal
          simp only [test, if_true, spec_ok, BindingResult]
          exact ⟨cursor.val, inside, written, rfl, fresh.2.symm.trans flag,
            fun h => equal (fresh.1.trans h)⟩
    · have test : ¬cursor < Slice.len map := by simpa using inside
      simp only [test, if_false, spec_ok, BindingResult]
      have equal : cursor.val = map.val.length := by omega
      simpa only [equal] using written
  · exact ⟨by simp, ⟨rfl, rfl, fun _ h => False.elim (by simp at h),
      fun _ _ => ⟨rfl, rfl⟩, fun _ h => False.elim (by simp at h)⟩⟩

theorem bind_initial_success (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (valid : ValidPlaceMap (Slice.len source) map (Slice.len initial))
    (flagWidth : assigned.val.length = initial.val.length)
    (agreement : InitialAgreement source map initial assigned) :
    ∃ current flags, bind_initial source map initial assigned = ok (.Ok (), current, flags) ∧
      BindingPrefix source map initial assigned current flags map.val.length := by
  obtain ⟨⟨result, current, flags⟩, equation, specification⟩ :=
    bind_initial_spec source map initial assigned valid flagWidth
  cases result with
  | Ok value => cases value; exact ⟨current, flags, equation, specification⟩
  | Err error =>
    cases error <;> simp only [BindingResult] at specification
    obtain ⟨cursor, inside, _, equal, present, different⟩ := specification
    exact (different (by simpa only [equal] using agreement cursor inside (by simpa only [equal] using present))).elim

theorem bind_initial_success_iff (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (valid : ValidPlaceMap (Slice.len source) map (Slice.len initial))
    (flagWidth : assigned.val.length = initial.val.length) :
    (∃ current flags, bind_initial source map initial assigned = ok (.Ok (), current, flags)) ↔
      InitialAgreement source map initial assigned := by
  constructor
  · rintro ⟨current, flags, equation⟩
    obtain ⟨result, emitted, specification⟩ :=
      bind_initial_spec source map initial assigned valid flagWidth
    have same : result = (.Ok (), current, flags) := Result.ok.inj (emitted.symm.trans equation)
    rw [same] at specification
    exact specification.compatible
  · intro agreement
    obtain ⟨current, flags, equation, _⟩ :=
      bind_initial_success source map initial assigned valid flagWidth agreement
    exact ⟨current, flags, equation⟩

private theorem binding_keeps_shared (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (current : Slice Std.U64) (flags : Slice Bool) (count : ℕ)
    (written : BindingPrefix source map initial assigned current flags count)
    (place : ℕ) (present : cell assigned false place = true) :
    cell current 0#u64 place = cell initial 0#u64 place ∧ cell flags false place = true := by
  by_cases image : ∃ i, i < count ∧ (placeAt map i).val = place
  · obtain ⟨i, hi, rfl⟩ := image
    exact ⟨(written.placed i hi).1.trans (written.compatible i hi present).symm,
      (written.placed i hi).2⟩
  · have unchanged := written.untouched place (fun i hi eq => image ⟨i, hi, eq⟩)
    exact ⟨unchanged.1, unchanged.2.trans present⟩

/-- Existing shared resources survive success and refusal, including the returned partial buffer. -/
theorem bind_initial_keeps_shared (source : Slice Std.U64) (map : Slice Std.Usize)
    (initial : Slice Std.U64) (assigned : Slice Bool)
    (valid : ValidPlaceMap (Slice.len source) map (Slice.len initial))
    (flagWidth : assigned.val.length = initial.val.length)
    (result : core.result.Result Unit PetriAssemblyError × Slice Std.U64 × Slice Bool)
    (emitted : bind_initial source map initial assigned = ok result)
    (place : ℕ) (present : cell assigned false place = true) :
    cell result.2.1 0#u64 place = cell initial 0#u64 place ∧
      cell result.2.2 false place = true := by
  obtain ⟨other, equation, specification⟩ := bind_initial_spec source map initial assigned valid flagWidth
  have same : other = result := Result.ok.inj (equation.symm.trans emitted)
  subst other
  rcases result with ⟨outcome, current, flags⟩
  cases outcome with
  | Ok value =>
    cases value
    exact binding_keeps_shared source map initial assigned current flags _ specification place present
  | Err error =>
    cases error <;> simp only [BindingResult] at specification
    obtain ⟨cursor, _, written, _⟩ := specification
    exact binding_keeps_shared source map initial assigned current flags cursor written place present

/-- Mathematical arc addition after the checked place map aligns a local row. -/
def rowSum (original source : Slice Std.U64) (map : Slice Std.Usize) (i : ℕ) : ℕ :=
  (cell original 0#u64 (placeAt map i).val).val + (cell source 0#u64 i).val

def RowsFit (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) : Prop :=
  ∀ i, i < map.val.length → rowSum pre sourcePre map i ≤ U64.max ∧
    rowSum post sourcePost map i ≤ U64.max

/-- Exact accumulated image and the untouched complement of the processed prefix. -/
structure RowPrefix (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post currentPre currentPost : Slice Std.U64) (count : ℕ) : Prop where
  preWidth : currentPre.val.length = pre.val.length
  postWidth : currentPost.val.length = post.val.length
  placed : ∀ i, i < count →
    (cell currentPre 0#u64 (placeAt map i).val).val = rowSum pre sourcePre map i ∧
    (cell currentPost 0#u64 (placeAt map i).val).val = rowSum post sourcePost map i
  untouched : ∀ place, (∀ i, i < count → (placeAt map i).val ≠ place) →
    cell currentPre 0#u64 place = cell pre 0#u64 place ∧
    cell currentPost 0#u64 place = cell post 0#u64 place

private theorem row_advance (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post currentPre currentPost : Slice Std.U64) (cursor : ℕ)
    (valid : ValidPlaceMap (Slice.len sourcePre) map (Slice.len pre))
    (postWidth : post.val.length = pre.val.length)
    (inside : cursor < map.val.length)
    (written : RowPrefix sourcePre sourcePost map pre post currentPre currentPost cursor)
    (nextPre nextPost : Std.U64)
    (sums : nextPre.val = rowSum pre sourcePre map cursor ∧
      nextPost.val = rowSum post sourcePost map cursor) :
    RowPrefix sourcePre sourcePost map pre post
      (currentPre.set (placeAt map cursor) nextPre)
      (currentPost.set (placeAt map cursor) nextPost) (cursor + 1) := by
  have target : (placeAt map cursor).val < pre.val.length := by
    simpa using valid.2.1 ⟨cursor, inside⟩
  have preInside : (placeAt map cursor).val < currentPre.val.length := by
    rw [written.preWidth]; exact target
  have postInside : (placeAt map cursor).val < currentPost.val.length := by
    rw [written.postWidth, postWidth]; exact target
  refine ⟨by simpa using written.preWidth, by simpa using written.postWidth, ?_, ?_⟩
  · intro i hi
    rw [cell_set currentPre 0#u64 _ _ preInside, cell_set currentPost 0#u64 _ _ postInside]
    by_cases equal : i = cursor
    · subst i; simpa using sums
    · have ne := mapped_ne map valid.2.2 i cursor (by omega) inside equal
      rw [if_neg ne, if_neg ne]
      exact written.placed i (by omega)
  · intro place outside
    have ne : place ≠ (placeAt map cursor).val := Ne.symm (outside cursor (by omega))
    rw [cell_set currentPre 0#u64 _ _ preInside, cell_set currentPost 0#u64 _ _ postInside,
      if_neg ne, if_neg ne]
    exact written.untouched place (fun i hi => outside i (by omega))

private theorem row_prefix_fits (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post currentPre currentPost : Slice Std.U64) (count : ℕ)
    (written : RowPrefix sourcePre sourcePost map pre post currentPre currentPost count)
    (i : ℕ) (inside : i < count) :
    rowSum pre sourcePre map i ≤ U64.max ∧ rowSum post sourcePost map i ≤ U64.max := by
  rw [← (written.placed i inside).1, ← (written.placed i inside).2]
  have bp := (cell currentPre 0#u64 (placeAt map i).val).hBounds
  have bo := (cell currentPost 0#u64 (placeAt map i).val).hBounds
  scalar_tac

/-- Refusal preserves both sums at the first overflowing coordinate. -/
def RowsResult (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) (event : Std.Usize)
    (result : core.result.Result Unit PetriAssemblyError × Slice Std.U64 × Slice Std.U64) : Prop :=
  match result.1 with
  | .Ok () => RowPrefix sourcePre sourcePost map pre post result.2.1 result.2.2 map.val.length
  | .Err (.WeightOverflow owner place side) => owner = event ∧
      ∃ cursor, cursor < map.val.length ∧
        RowPrefix sourcePre sourcePost map pre post result.2.1 result.2.2 cursor ∧
        placeAt map cursor = place ∧
        AccumulationResult (cell pre 0#u64 place.val) (cell post 0#u64 place.val)
          (cell sourcePre 0#u64 cursor) (cell sourcePost 0#u64 cursor) (.Err side)
  | .Err _ => False

theorem add_rows_spec (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) (event : Std.Usize)
    (valid : ValidPlaceMap (Slice.len sourcePre) map (Slice.len pre))
    (sourceWidth : sourcePost.val.length = sourcePre.val.length)
    (postWidth : post.val.length = pre.val.length) :
    ∃ result, add_rows map sourcePre sourcePost pre post event = ok result ∧
      RowsResult sourcePre sourcePost map pre post event result := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun state : Slice Std.U64 × Slice Std.U64 × Std.Usize => map.val.length - state.2.2.val)
    (inv := fun state => state.2.2.val ≤ map.val.length ∧
      RowPrefix sourcePre sourcePost map pre post state.1 state.2.1 state.2.2.val)
  · rintro ⟨currentPre, currentPost, cursor⟩ ⟨bound, written⟩
    dsimp only at bound written
    unfold add_rows_loop.body
    by_cases inside : cursor.val < map.val.length
    · have test : cursor < Slice.len map := by simpa using inside
      have mapWidth : map.val.length = sourcePre.val.length := by simpa using valid.1
      have sourcePreInside : cursor.val < sourcePre.val.length := by omega
      have sourcePostInside : cursor.val < sourcePost.val.length := by omega
      have target : (placeAt map cursor.val).val < pre.val.length := by
        simpa using valid.2.1 ⟨cursor.val, inside⟩
      have preInside : (placeAt map cursor.val).val < currentPre.val.length := by
        rw [written.preWidth]; exact target
      have postInside : (placeAt map cursor.val).val < currentPost.val.length := by
        rw [written.postWidth, postWidth]; exact target
      have fresh := written.untouched (placeAt map cursor.val).val (fun i hi =>
        mapped_ne map valid.2.2 i cursor.val (by omega) inside (by omega))
      simp only [test, if_pos]
      rw [show Slice.index_usize map cursor = ok (placeAt map cursor.val) by
        rw [index_eq map cursor inside, placeAt_eq map _ inside]]
      simp only [bind_tc_ok]
      erw [cell_index_eq currentPre 0#u64 (placeAt map cursor.val) preInside]
      simp only [bind_tc_ok]
      erw [cell_index_eq currentPost 0#u64 (placeAt map cursor.val) postInside]
      simp only [bind_tc_ok]
      erw [cell_index_eq sourcePre 0#u64 cursor sourcePreInside]
      simp only [bind_tc_ok]
      erw [cell_index_eq sourcePost 0#u64 cursor sourcePostInside]
      simp only [bind_tc_ok]
      rw [fresh.1, fresh.2]
      obtain ⟨sum, arithmetic, classification⟩ := accumulate_spec
        (cell pre 0#u64 (placeAt map cursor.val).val) (cell post 0#u64 (placeAt map cursor.val).val)
        (cell sourcePre 0#u64 cursor.val) (cell sourcePost 0#u64 cursor.val)
      rw [arithmetic]
      simp only [bind_tc_ok]
      cases sum with
      | Err side =>
        simp only [spec_ok, RowsResult]
        exact ⟨True.intro, cursor.val, inside, written, rfl, classification⟩
      | Ok pair =>
        rcases pair with ⟨nextPre, nextPost⟩
        simp only [uncurry_apply_pair]
        obtain ⟨_, preUpdate, rfl⟩ := spec_imp_exists
          (Slice.update_spec currentPre (placeAt map cursor.val) nextPre preInside)
        obtain ⟨_, postUpdate, rfl⟩ := spec_imp_exists
          (Slice.update_spec currentPost (placeAt map cursor.val) nextPost postInside)
        erw [preUpdate]
        simp only [bind_tc_ok]
        erw [postUpdate]
        simp only [bind_tc_ok]
        have scalarBound := map.property
        obtain ⟨next, advance, nextVal⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        rw [advance]
        simp only [bind_tc_ok, spec_ok]
        have nextEq : next.val = cursor.val + 1 := by simpa using nextVal
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [nextEq]
        exact row_advance sourcePre sourcePost map pre post currentPre currentPost cursor.val
          valid postWidth inside written nextPre nextPost classification
    · have test : ¬cursor < Slice.len map := by simpa using inside
      simp only [test, if_false, spec_ok, RowsResult]
      have equal : cursor.val = map.val.length := by omega
      simpa only [equal] using written
  · exact ⟨by simp, ⟨rfl, rfl, fun _ h => False.elim (by simp at h), fun _ _ => ⟨rfl, rfl⟩⟩⟩

theorem add_rows_success (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) (event : Std.Usize)
    (valid : ValidPlaceMap (Slice.len sourcePre) map (Slice.len pre))
    (sourceWidth : sourcePost.val.length = sourcePre.val.length)
    (postWidth : post.val.length = pre.val.length)
    (fits : RowsFit sourcePre sourcePost map pre post) :
    ∃ currentPre currentPost, add_rows map sourcePre sourcePost pre post event = ok (.Ok (), currentPre, currentPost) ∧
      RowPrefix sourcePre sourcePost map pre post currentPre currentPost map.val.length := by
  obtain ⟨⟨result, currentPre, currentPost⟩, equation, specification⟩ :=
    add_rows_spec sourcePre sourcePost map pre post event valid sourceWidth postWidth
  cases result with
  | Ok value => cases value; exact ⟨currentPre, currentPost, equation, specification⟩
  | Err error =>
    cases error <;> simp only [RowsResult] at specification
    rename_i owner place side
    obtain ⟨_, cursor, inside, _, equal, overflow⟩ := specification
    have bounds := fits cursor inside
    simp only [rowSum, equal] at bounds
    cases side <;> simp only [AccumulationResult] at overflow <;> omega

theorem add_rows_success_iff (sourcePre sourcePost : Slice Std.U64) (map : Slice Std.Usize)
    (pre post : Slice Std.U64) (event : Std.Usize)
    (valid : ValidPlaceMap (Slice.len sourcePre) map (Slice.len pre))
    (sourceWidth : sourcePost.val.length = sourcePre.val.length)
    (postWidth : post.val.length = pre.val.length) :
    (∃ currentPre currentPost, add_rows map sourcePre sourcePost pre post event = ok (.Ok (), currentPre, currentPost)) ↔
      RowsFit sourcePre sourcePost map pre post := by
  constructor
  · rintro ⟨currentPre, currentPost, equation⟩
    obtain ⟨result, emitted, specification⟩ :=
      add_rows_spec sourcePre sourcePost map pre post event valid sourceWidth postWidth
    have same : result = (.Ok (), currentPre, currentPost) := Result.ok.inj (emitted.symm.trans equation)
    rw [same] at specification
    exact fun i hi => row_prefix_fits sourcePre sourcePost map pre post currentPre currentPost _ specification i hi
  · intro fits
    obtain ⟨currentPre, currentPost, equation, _⟩ :=
      add_rows_success sourcePre sourcePost map pre post event valid sourceWidth postWidth fits
    exact ⟨currentPre, currentPost, equation⟩

end Minerva.Verification.PetriAssembly

/-- info: 'Minerva.Verification.PetriAssembly.coverage_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.coverage_spec

/-- info: 'Minerva.Verification.PetriAssembly.coverage_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.coverage_success_iff

/-- info: 'Minerva.Verification.PetriAssembly.accumulate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.accumulate_spec

/-- info: 'Minerva.Verification.PetriAssembly.accumulate_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.accumulate_success_iff

/-- info: 'Minerva.Verification.PetriAssembly.prefix_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.prefix_spec

/-- info: 'Minerva.Verification.PetriAssembly.place_map_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.place_map_spec

/-- info: 'Minerva.Verification.PetriAssembly.place_map_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.place_map_success_iff

/-- info: 'Minerva.Verification.PetriAssembly.place_map_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.place_map_embedding

/-- info: 'Minerva.Verification.PetriAssembly.bind_initial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.bind_initial_spec

/-- info: 'Minerva.Verification.PetriAssembly.bind_initial_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.bind_initial_success

/-- info: 'Minerva.Verification.PetriAssembly.bind_initial_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.bind_initial_success_iff

/-- info: 'Minerva.Verification.PetriAssembly.bind_initial_keeps_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.bind_initial_keeps_shared

/-- info: 'Minerva.Verification.PetriAssembly.add_rows_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.add_rows_spec

/-- info: 'Minerva.Verification.PetriAssembly.add_rows_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.add_rows_success

/-- info: 'Minerva.Verification.PetriAssembly.add_rows_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriAssembly.add_rows_success_iff
