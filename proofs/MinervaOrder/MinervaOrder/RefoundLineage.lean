/-
The refound lineage algebra.

`RefoundMap::translate` in `minerva/src/metis/rhapsody/refound/mod.rs` is,
per station, a three-branch total read: a live-at-cut counter
compacts to its walk-order image, a counter above the frozen ceiling
shifts affinely, and an unmapped prefix counter has no image. The
shipped crate consumes the map during the boundary and retains it
for zero generations; the report asks what a reference that
skips a boundary can still mean.

This module is the identity half of the answer, hash-free and
order-free. The per-station maps form a family closed under
composition, with an exact closed form on the ceiling and the live
count. The consequences the crate needs:

* `comp_translate` — resolution through the composite equals
  resolution through the chain, counter by counter, so the eagerly
  composed map (the report's family C) and the retained chain of
  direct maps (family B) are one resolver;
* `comp_lawful` and `translate_eq_none_iff` — the composite is again
  lawful, and mapping absence stays absent across any number of
  boundaries; neither theorem attributes removal provenance to `none`;
* `composite_translate` and `resolve_append` — the lineage laws for
  a whole retained list of boundaries, with the first unmapped result
  terminal for resolution;
* closure itself — the composite lives in the same shape the frozen
  `REFOUND_MAP_WIRE_V1` frame carries, so multi-boundary lineage
  needs no second wire version.

The conclusions quantify over this Lean model, never over Rust
source, a compiler, or a binary (ruling R-133). The shipped affine
arithmetic is separately pinned by the Kani harness beside
`translate`; walk-order preservation across one boundary stays with
the Creusot `remint` contract and the sequence tests. This module
deliberately carries no order plane and no hash.
-/
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

namespace MinervaOrder

namespace Refound

/-- One station's half of a refound map: the frozen cut ceiling, the
live count (the compacted range's width), and the compacted partial
map. Mirrors the per-station reading of `RefoundMap`. -/
@[ext]
structure StationMap where
  ceiling : ℕ
  live : ℕ
  compacted : ℕ → Option ℕ

/-- What `refound` constructs and the wire frame enforces. The
compacted domain sits inside the sealed prefix `1..=ceiling`, the
range is exactly the initial segment `1..=live` (entry position is
the new index), and the map is injective. -/
structure Lawful (m : StationMap) : Prop where
  dom_pos : ∀ {x y}, m.compacted x = some y → 1 ≤ x
  dom_le : ∀ {x y}, m.compacted x = some y → x ≤ m.ceiling
  range_pos : ∀ {x y}, m.compacted x = some y → 1 ≤ y
  range_le : ∀ {x y}, m.compacted x = some y → y ≤ m.live
  inj : ∀ {x₁ x₂ y}, m.compacted x₁ = some y → m.compacted x₂ = some y → x₁ = x₂
  surj : ∀ {y}, 1 ≤ y → y ≤ m.live → ∃ x, m.compacted x = some y

/-- The shipped read, branch for branch: the compacted image first,
then the affine window above the ceiling, then the refusal. -/
def StationMap.translate (m : StationMap) (x : ℕ) : Option ℕ :=
  match m.compacted x with
  | some y => some y
  | none => if m.ceiling < x then some (m.live + (x - m.ceiling)) else none

open StationMap

/-- The compacted branch. -/
theorem translate_of_compacted {m : StationMap} {x y : ℕ}
    (h : m.compacted x = some y) : m.translate x = some y := by
  unfold StationMap.translate
  rw [h]

/-- The window branch and the refusal, once the compacted map is
silent. -/
theorem translate_of_none {m : StationMap} {x : ℕ} (h : m.compacted x = none) :
    m.translate x =
      if m.ceiling < x then some (m.live + (x - m.ceiling)) else none := by
  unfold StationMap.translate
  rw [h]

/-- Destructor for a successful translation: the image came from the
compacted map, or from the affine window with its exact value. -/
theorem translate_cases {m : StationMap} {x y : ℕ} (h : m.translate x = some y) :
    m.compacted x = some y ∨
      (m.compacted x = none ∧ m.ceiling < x ∧ y = m.live + (x - m.ceiling)) := by
  cases hc : m.compacted x with
  | some z =>
      rw [translate_of_compacted hc] at h
      exact Or.inl h
  | none =>
      rw [translate_of_none hc] at h
      by_cases hx : m.ceiling < x
      · rw [if_pos hx] at h
        exact Or.inr ⟨rfl, hx, (Option.some.inj h).symm⟩
      · rw [if_neg hx] at h
        exact absurd h (by simp)

/-- Translation is absent exactly for an unmapped counter at or below
the ceiling. A decoded map may contain sparse gaps there, so the theorem
proves no removal provenance. No lawfulness is needed; the branch
structure alone decides. -/
theorem translate_eq_none_iff {m : StationMap} {x : ℕ} :
    m.translate x = none ↔ m.compacted x = none ∧ x ≤ m.ceiling := by
  cases hc : m.compacted x with
  | some z => simp [translate_of_compacted hc]
  | none =>
      rw [translate_of_none hc]
      by_cases hx : m.ceiling < x
      · rw [if_pos hx]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨-, hle⟩
          exact absurd hle (by omega)
      · rw [if_neg hx]
        exact ⟨fun _ => ⟨rfl, by omega⟩, fun _ => rfl⟩

/-- A translation never emits zero: the crossing back into identity
space never refuses. The shipped Kani harness pins this for the
affine branch; lawfulness extends it to the compacted branch. -/
theorem translate_pos {m : StationMap} (hm : Lawful m) {x y : ℕ}
    (h : m.translate x = some y) : 1 ≤ y := by
  rcases translate_cases h with hc | ⟨_, hlt, hy⟩
  · exact hm.range_pos hc
  · omega

/-- The compacted image stays inside the initial segment; the affine
image stays strictly above it. -/
theorem translate_bounds {m : StationMap} (hm : Lawful m) {x y : ℕ}
    (h : m.translate x = some y) :
    (m.compacted x = some y ∧ y ≤ m.live) ∨ (m.live < y ∧ m.ceiling < x) := by
  rcases translate_cases h with hc | ⟨_, hlt, hy⟩
  · exact Or.inl ⟨hc, hm.range_le hc⟩
  · exact Or.inr ⟨by omega, hlt⟩

/-- Injectivity over the whole domain: the two branches are injective
separately and their ranges are disjoint at `live`. -/
theorem translate_injective {m : StationMap} (hm : Lawful m) {x₁ x₂ y : ℕ}
    (h₁ : m.translate x₁ = some y) (h₂ : m.translate x₂ = some y) : x₁ = x₂ := by
  rcases translate_cases h₁ with hc₁ | ⟨_, hlt₁, hy₁⟩ <;>
    rcases translate_cases h₂ with hc₂ | ⟨_, hlt₂, hy₂⟩
  · exact hm.inj hc₁ hc₂
  · have := hm.range_le hc₁
    omega
  · have := hm.range_le hc₂
    omega
  · omega

/-- Surjectivity onto the positive counters: every new identity has
exactly one old name. With `translate_injective`, a lawful station
map is a partial bijection from its domain onto `1..`. -/
theorem translate_surjective {m : StationMap} (hm : Lawful m) {y : ℕ} (hy : 1 ≤ y) :
    ∃ x, m.translate x = some y := by
  by_cases h : y ≤ m.live
  · obtain ⟨x, hx⟩ := hm.surj hy h
    exact ⟨x, translate_of_compacted hx⟩
  · refine ⟨m.ceiling + (y - m.live), ?_⟩
    have hc : m.compacted (m.ceiling + (y - m.live)) = none := by
      cases hcc : m.compacted (m.ceiling + (y - m.live)) with
      | none => rfl
      | some z =>
          have := hm.dom_le hcc
          omega
    have hval : m.live + (m.ceiling + (y - m.live) - m.ceiling) = y := by omega
    rw [translate_of_none hc, if_pos (by omega), hval]

/-- The live count never exceeds the ceiling: floor perfection forces
the bound the shipped affine comment asserts and the Kani harness
assumes. Pigeonhole over the sealed prefix. -/
theorem live_le_ceiling {m : StationMap} (hm : Lawful m) : m.live ≤ m.ceiling := by
  classical
  by_contra hc
  choose pre hpre using fun (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ m.live) => hm.surj h1 h2
  have hmaps : ∀ y ∈ Finset.Icc 1 m.live,
      (if h : 1 ≤ y ∧ y ≤ m.live then pre y h.1 h.2 else 0) ∈ Finset.Icc 1 m.ceiling := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hy
    rw [dif_pos ⟨h1, h2⟩]
    exact Finset.mem_Icc.mpr ⟨hm.dom_pos (hpre y h1 h2), hm.dom_le (hpre y h1 h2)⟩
  have hcard : (Finset.Icc 1 m.ceiling).card < (Finset.Icc 1 m.live).card := by
    simp only [Nat.card_Icc]
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  obtain ⟨h11, h12⟩ := Finset.mem_Icc.mp hy₁
  obtain ⟨h21, h22⟩ := Finset.mem_Icc.mp hy₂
  rw [dif_pos ⟨h11, h12⟩, dif_pos ⟨h21, h22⟩] at heq
  have e₁ := hpre y₁ h11 h12
  have e₂ := hpre y₂ h21 h22
  rw [heq] at e₁
  exact hne (Option.some.inj (e₁.symm.trans e₂))

/-! ## Composition

`Fits m n` says the later boundary's ceiling covers the earlier
boundary's survivors — which the protocol guarantees, because every
survivor is woven into the successor epoch below its cut. Under it
the composite of two lawful maps is again a map of the same shape,
with an exact closed form. -/

/-- The abutment condition: `n`'s sealed prefix covers `m`'s
survivors. -/
def Fits (m n : StationMap) : Prop := m.live ≤ n.ceiling

/-- The composite boundary, `m` first (the earlier boundary), then
`n`. The closed form: the composite ceiling extends `m`'s by the part
of `n`'s window that `m`'s survivors do not fill; the composite live
count is `n`'s; the composite compacted map is the chained
resolution, restricted to the composite prefix. -/
def StationMap.comp (n m : StationMap) : StationMap where
  ceiling := m.ceiling + (n.ceiling - m.live)
  live := n.live
  compacted := fun x =>
    if m.ceiling + (n.ceiling - m.live) < x then none
    else (m.translate x).bind n.translate

/-- The fundamental theorem: resolving through the composite equals
resolving through the chain, at every counter (the report's Law 7,
lifted to the total three-branch read). In particular an unmapped result
at the first boundary stays unmapped, and translation output feeds the
next boundary with no re-tagging (Law 8). -/
theorem comp_translate {m n : StationMap} (hm : Lawful m) (hn : Lawful n)
    (hf : Fits m n) (x : ℕ) :
    (comp n m).translate x = (m.translate x).bind n.translate := by
  unfold Fits at hf
  by_cases hx : m.ceiling + (n.ceiling - m.live) < x
  · -- Above the composite ceiling: both sides are the affine chain.
    have hmc : m.compacted x = none := by
      cases hcc : m.compacted x with
      | none => rfl
      | some z =>
          have := hm.dom_le hcc
          omega
    have hmx : m.translate x = some (m.live + (x - m.ceiling)) := by
      rw [translate_of_none hmc, if_pos (by omega)]
    have hnc : n.compacted (m.live + (x - m.ceiling)) = none := by
      cases hcc : n.compacted (m.live + (x - m.ceiling)) with
      | none => rfl
      | some z =>
          have := hn.dom_le hcc
          omega
    have hcomp : (comp n m).compacted x = none := by
      simp only [StationMap.comp, if_pos hx]
    rw [translate_of_none hcomp, hmx]
    simp only [StationMap.comp, if_pos hx, Option.bind_some]
    rw [translate_of_none hnc, if_pos (by omega)]
    congr 1
    omega
  · -- At or below: the composite's compacted entry is the chain.
    have hcomp : (comp n m).compacted x = (m.translate x).bind n.translate := by
      simp only [StationMap.comp, if_neg hx]
    cases hb : (m.translate x).bind n.translate with
    | some y =>
        rw [hb] at hcomp
        exact translate_of_compacted hcomp
    | none =>
        rw [hb] at hcomp
        rw [translate_of_none hcomp]
        simp only [StationMap.comp]
        rw [if_neg hx]

/-- Closure: the composite of lawful maps is lawful, so it lives in
the same family — and therefore in the same frozen wire frame. -/
theorem comp_lawful {m n : StationMap} (hm : Lawful m) (hn : Lawful n)
    (hf : Fits m n) : Lawful (comp n m) where
  dom_pos := by
    intro x y h
    simp only [StationMap.comp] at h
    split at h
    · exact absurd h (by simp)
    · cases hmx : m.translate x with
      | none => rw [hmx] at h; exact absurd h (by simp)
      | some z =>
          rcases translate_cases hmx with hc | ⟨_, hlt, _⟩
          · exact hm.dom_pos hc
          · omega
  dom_le := by
    intro x y h
    simp only [StationMap.comp] at h
    split at h
    · exact absurd h (by simp)
    · simp only [StationMap.comp]
      omega
  range_pos := by
    intro x y h
    simp only [StationMap.comp] at h
    split at h
    · exact absurd h (by simp)
    · cases hmx : m.translate x with
      | none => rw [hmx] at h; exact absurd h (by simp)
      | some z =>
          rw [hmx] at h
          simp only [Option.bind_some] at h
          exact translate_pos hn h
  range_le := by
    intro x y h
    unfold Fits at hf
    simp only [StationMap.comp] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hx
      cases hmx : m.translate x with
      | none => rw [hmx] at h; exact absurd h (by simp)
      | some z =>
          rw [hmx] at h
          simp only [Option.bind_some] at h
          rcases translate_bounds hn h with ⟨_, hle⟩ | ⟨hgt, hcz⟩
          · exact hle
          · -- The middle value sits above `n`'s ceiling, so `x` sits
            -- above the composite ceiling, against the guard.
            exfalso
            rcases translate_cases hmx with hc | ⟨_, hlt, hz⟩
            · have := hm.range_le hc
              omega
            · omega
  inj := by
    intro x₁ x₂ y h₁ h₂
    simp only [StationMap.comp] at h₁ h₂
    split at h₁
    · exact absurd h₁ (by simp)
    · split at h₂
      · exact absurd h₂ (by simp)
      · cases hm₁ : m.translate x₁ with
        | none => rw [hm₁] at h₁; exact absurd h₁ (by simp)
        | some z₁ =>
            cases hm₂ : m.translate x₂ with
            | none => rw [hm₂] at h₂; exact absurd h₂ (by simp)
            | some z₂ =>
                rw [hm₁] at h₁
                rw [hm₂] at h₂
                simp only [Option.bind_some] at h₁ h₂
                have hz := translate_injective hn h₁ h₂
                subst hz
                exact translate_injective hm hm₁ hm₂
  surj := by
    intro y hy₁ hy₂
    unfold Fits at hf
    obtain ⟨z, hz⟩ := hn.surj hy₁ hy₂
    have hz₁ : 1 ≤ z := hn.dom_pos hz
    have hz₂ : z ≤ n.ceiling := hn.dom_le hz
    obtain ⟨x, hx⟩ := translate_surjective hm hz₁
    refine ⟨x, ?_⟩
    have hguard : ¬ m.ceiling + (n.ceiling - m.live) < x := by
      rcases translate_cases hx with hc | ⟨_, hlt, hzv⟩
      · have := hm.dom_le hc
        omega
      · omega
    simp only [StationMap.comp, if_neg hguard]
    rw [hx]
    simp only [Option.bind_some]
    exact translate_of_compacted hz

/-- The identity map at width `c`: everything below `c` survives in
place, the window shifts by zero. -/
def idMap (c : ℕ) : StationMap where
  ceiling := c
  live := c
  compacted := fun x => if 1 ≤ x ∧ x ≤ c then some x else none

theorem idMap_lawful (c : ℕ) : Lawful (idMap c) where
  dom_pos := by
    intro x y h
    simp only [idMap] at h
    split at h <;> simp_all
  dom_le := by
    intro x y h
    simp only [idMap] at h
    split at h <;> simp_all [idMap]
  range_pos := by
    intro x y h
    simp only [idMap] at h
    split at h
    · cases h
      simp_all
    · simp_all
  range_le := by
    intro x y h
    simp only [idMap] at h
    split at h
    · cases h
      simp_all [idMap]
    · simp_all
  inj := by
    intro x₁ x₂ y h₁ h₂
    simp only [idMap] at h₁ h₂
    split at h₁ <;> split at h₂ <;> simp_all
  surj := by
    intro y h₁ h₂
    refine ⟨y, ?_⟩
    simp only [idMap] at h₂ ⊢
    rw [if_pos ⟨h₁, h₂⟩]

/-- The identity translates every positive counter to itself. -/
theorem idMap_translate (c x : ℕ) :
    (idMap c).translate x = if 1 ≤ x then some x else none := by
  by_cases h : 1 ≤ x ∧ x ≤ c
  · rw [translate_of_compacted (show (idMap c).compacted x = some x by
      simp only [idMap]; rw [if_pos h]), if_pos h.1]
  · have hc : (idMap c).compacted x = none := by
      simp only [idMap]
      rw [if_neg h]
    rw [translate_of_none hc]
    simp only [idMap]
    by_cases h1 : 1 ≤ x
    · have hcx : c < x := by omega
      rw [if_pos hcx, if_pos h1]
      congr 1
      omega
    · rw [if_neg (by omega), if_neg h1]

/-- Pre-composing with the identity at the earlier boundary's exact
width is invisible. -/
theorem comp_idMap_right {m : StationMap} (hm : Lawful m) :
    comp m (idMap m.ceiling) = m := by
  refine StationMap.ext ?_ rfl (funext fun x => ?_)
  · show m.ceiling + (m.ceiling - m.ceiling) = m.ceiling
    omega
  · show (if m.ceiling + (m.ceiling - m.ceiling) < x then none
      else ((idMap m.ceiling).translate x).bind m.translate) = m.compacted x
    rw [idMap_translate]
    by_cases hx : m.ceiling < x
    · rw [if_pos (by omega)]
      cases hc : m.compacted x with
      | none => rfl
      | some y =>
          have := hm.dom_le hc
          omega
    · rw [if_neg (by omega)]
      by_cases h1 : 1 ≤ x
      · rw [if_pos h1]
        simp only [Option.bind_some]
        cases hc : m.compacted x with
        | some y => exact translate_of_compacted hc
        | none => rw [translate_of_none hc, if_neg hx]
      · rw [if_neg h1]
        simp only [Option.bind_none]
        cases hc : m.compacted x with
        | none => rfl
        | some y =>
            have := hm.dom_pos hc
            omega

/-- Post-composing with the identity at the earlier boundary's live
width is invisible. Together with `comp_idMap_right`, a lawful
station map is a morphism from width `ceiling` to width `live`. -/
theorem comp_idMap_left {m : StationMap} (hm : Lawful m) :
    comp (idMap m.live) m = m := by
  refine StationMap.ext ?_ rfl (funext fun x => ?_)
  · show m.ceiling + (m.live - m.live) = m.ceiling
    omega
  · show (if m.ceiling + (m.live - m.live) < x then none
      else (m.translate x).bind (idMap m.live).translate) = m.compacted x
    by_cases hx : m.ceiling + (m.live - m.live) < x
    · rw [if_pos hx]
      cases hc : m.compacted x with
      | none => rfl
      | some y =>
          have := hm.dom_le hc
          omega
    · rw [if_neg hx]
      cases hmx : m.translate x with
      | none =>
          simp only [Option.bind_none]
          exact (translate_eq_none_iff.mp hmx).1.symm
      | some y =>
          simp only [Option.bind_some]
          rw [idMap_translate, if_pos (translate_pos hm hmx)]
          rcases translate_cases hmx with hc | ⟨hc, hlt, _⟩
          · exact hc.symm
          · omega

/-- Composability with the later map is unchanged by an earlier
composite. -/
theorem fits_comp_left {m n p : StationMap} (h : Fits n p) : Fits (comp n m) p := h

/-- The earlier abutment survives extending the later composite. -/
theorem fits_comp_right {m n p : StationMap} (h : Fits m n) :
    Fits m (comp p n) := by
  unfold Fits at *
  simp only [StationMap.comp]
  omega

/-- Associativity, on the nose: the composite ceilings agree by exact
arithmetic under the abutments, and the compacted maps agree by
`comp_translate` and the associativity of chained resolution. -/
theorem comp_assoc {m n p : StationMap} (hm : Lawful m) (hn : Lawful n)
    (hp : Lawful p) (h₁ : Fits m n) (h₂ : Fits n p) :
    comp p (comp n m) = comp (comp p n) m := by
  have h₁' : m.live ≤ n.ceiling := h₁
  have h₂' : n.live ≤ p.ceiling := h₂
  have hceil : (comp n m).ceiling + (p.ceiling - (comp n m).live) =
      m.ceiling + ((comp p n).ceiling - m.live) := by
    simp only [StationMap.comp]
    omega
  refine StationMap.ext hceil rfl (funext fun x => ?_)
  · show (if (comp n m).ceiling + (p.ceiling - (comp n m).live) < x then none
        else ((comp n m).translate x).bind p.translate) =
      (if m.ceiling + ((comp p n).ceiling - m.live) < x then none
        else (m.translate x).bind (comp p n).translate)
    rw [hceil]
    by_cases hx : m.ceiling + ((comp p n).ceiling - m.live) < x
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx, comp_translate hm hn h₁ x]
      cases hmx : m.translate x with
      | none => simp
      | some y =>
          simp only [Option.bind_some]
          exact (comp_translate hn hp h₂ y).symm

/-! ## Lineage

A retained list of boundary maps, oldest first. `resolve` is the
chained resolution; `composite` is the eagerly composed single map.
`composite_translate` says retaining the one composite map is
observationally equal to retaining the whole chain — the report's
family B and family C are one resolver — and `resolve_append` gives
the first-unmapped-result law across any split of the lineage. -/

/-- Chained resolution through a lineage, oldest boundary first. -/
def resolve (l : List StationMap) (x : ℕ) : Option ℕ :=
  l.foldl (fun acc n => acc.bind n.translate) (some x)

/-- The eagerly composed lineage, folded onto a base map. -/
def composite (m : StationMap) (l : List StationMap) : StationMap :=
  l.foldl (fun acc n => comp n acc) m

theorem foldl_bind (l : List StationMap) (o : Option ℕ) :
    l.foldl (fun acc n => acc.bind n.translate) o = o.bind (resolve l) := by
  induction l generalizing o with
  | nil => cases o <;> simp [resolve]
  | cons n l ih =>
      cases o with
      | none =>
          have h1 : List.foldl (fun acc n => acc.bind n.translate) (none : Option ℕ) (n :: l)
              = List.foldl (fun acc n => acc.bind n.translate) (none : Option ℕ) l := rfl
          rw [h1, ih]
          rfl
      | some x =>
          have h1 : List.foldl (fun acc n => acc.bind n.translate) (some x) (n :: l)
              = List.foldl (fun acc n => acc.bind n.translate) (n.translate x) l := rfl
          rw [h1, ih]
          show (n.translate x).bind (resolve l) = resolve (n :: l) x
          have h2 : resolve (n :: l) x
              = List.foldl (fun acc n => acc.bind n.translate) (n.translate x) l := rfl
          rw [h2, ih]

/-- One boundary peels off the front of a lineage. -/
theorem resolve_cons (n : StationMap) (l : List StationMap) (x : ℕ) :
    resolve (n :: l) x = (n.translate x).bind (resolve l) := by
  unfold resolve
  simp only [List.foldl_cons, Option.bind_some]
  exact foldl_bind l (n.translate x)

/-- Splitting a lineage splits its resolution; an unmapped result in the
prefix remains unmapped for the whole lineage. -/
theorem resolve_append (l₁ l₂ : List StationMap) (x : ℕ) :
    resolve (l₁ ++ l₂) x = (resolve l₁ x).bind (resolve l₂) := by
  unfold resolve
  rw [List.foldl_append]
  exact foldl_bind l₂ _

/-- Lawfulness of the eager composite, given a lawful chain that
abuts pairwise. -/
theorem composite_lawful {m : StationMap} {l : List StationMap}
    (hm : Lawful m) (hl : ∀ n ∈ l, Lawful n) (hc : List.IsChain Fits (m :: l)) :
    Lawful (composite m l) := by
  induction l generalizing m with
  | nil => exact hm
  | cons n l ih =>
      have hn : Lawful n := hl n (by simp)
      obtain ⟨hf, htail⟩ := List.isChain_cons_cons.mp hc
      exact ih (comp_lawful hm hn hf) (fun p hp => hl p (by simp [hp]))
        (by
          cases l with
          | nil => exact .singleton _
          | cons q l =>
              obtain ⟨hq, hrest⟩ := List.isChain_cons_cons.mp htail
              exact List.isChain_cons_cons.mpr ⟨hq, hrest⟩)

/-- The zero-retention equivalence for lineage: the one eagerly
composed map resolves exactly as the retained chain of direct maps,
at every counter. Retaining the composite forgets nothing. -/
theorem composite_translate {m : StationMap} {l : List StationMap}
    (hm : Lawful m) (hl : ∀ n ∈ l, Lawful n) (hc : List.IsChain Fits (m :: l)) (x : ℕ) :
    (composite m l).translate x = (m.translate x).bind (resolve l) := by
  induction l generalizing m with
  | nil =>
      show m.translate x = (m.translate x).bind (resolve [])
      cases hmx : m.translate x <;> simp [resolve]
  | cons n l ih =>
      have hn : Lawful n := hl n (by simp)
      obtain ⟨hf, htail⟩ := List.isChain_cons_cons.mp hc
      have hchain : List.IsChain Fits (comp n m :: l) := by
        cases l with
        | nil => exact .singleton _
        | cons q l =>
            obtain ⟨hq, hrest⟩ := List.isChain_cons_cons.mp htail
            exact List.isChain_cons_cons.mpr ⟨hq, hrest⟩
      have step := ih (comp_lawful hm hn hf) (fun p hp => hl p (by simp [hp])) hchain
      show (composite (comp n m) l).translate x = _
      rw [step, comp_translate hm hn hf x]
      cases hmx : m.translate x with
      | none => simp
      | some y =>
          simp only [Option.bind_some]
          exact (resolve_cons n l y).symm

end Refound

end MinervaOrder

/-! ## Axiom guards -/

/-- info: 'MinervaOrder.Refound.translate_eq_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_eq_none_iff

/-- info: 'MinervaOrder.Refound.translate_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_pos

/-- info: 'MinervaOrder.Refound.translate_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_injective

/-- info: 'MinervaOrder.Refound.translate_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_surjective

/--
info: 'MinervaOrder.Refound.live_le_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.Refound.live_le_ceiling

/-- info: 'MinervaOrder.Refound.comp_translate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.comp_translate

/-- info: 'MinervaOrder.Refound.comp_lawful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.comp_lawful

/--
info: 'MinervaOrder.Refound.comp_idMap_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.Refound.comp_idMap_right

/--
info: 'MinervaOrder.Refound.comp_idMap_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MinervaOrder.Refound.comp_idMap_left

/-- info: 'MinervaOrder.Refound.comp_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.comp_assoc

/-- info: 'MinervaOrder.Refound.resolve_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.resolve_append

/-- info: 'MinervaOrder.Refound.composite_lawful' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.composite_lawful

/-- info: 'MinervaOrder.Refound.composite_translate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.composite_translate

/-- info: 'MinervaOrder.Refound.StationMap.ext' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Refound.StationMap.ext

/-- info: 'MinervaOrder.Refound.StationMap.ext_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Refound.StationMap.ext_iff

/-- info: 'MinervaOrder.Refound.translate_of_compacted' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_of_compacted

/-- info: 'MinervaOrder.Refound.translate_of_none' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_of_none

/-- info: 'MinervaOrder.Refound.translate_cases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_cases

/-- info: 'MinervaOrder.Refound.translate_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.translate_bounds

/-- info: 'MinervaOrder.Refound.idMap_lawful' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.idMap_lawful

/-- info: 'MinervaOrder.Refound.idMap_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.idMap_translate

/-- info: 'MinervaOrder.Refound.fits_comp_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Refound.fits_comp_left

/-- info: 'MinervaOrder.Refound.fits_comp_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.fits_comp_right

/-- info: 'MinervaOrder.Refound.foldl_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.foldl_bind

/-- info: 'MinervaOrder.Refound.resolve_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Refound.resolve_cons
