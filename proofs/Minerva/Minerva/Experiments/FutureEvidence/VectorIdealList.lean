import Minerva.Experiments.FutureEvidence.VectorWidthBound

/-!
# Omega-ideal lists that prove losing queries in every dimension

 (report lines 100-104, 195-199) and (report lines 80-95, 136-156); audit
G10. The model is the source of `VectorBoxInvariant` with `d` counters.

An endpoint `u : Fin d → Option Nat` names the ideal of all markings `x` with
`x j ≤ m` whenever `u j = some m`; `none` is ω (`memI`). `leI` is inclusion on endpoints
(`leI_iff`). An edge `e` is enabled at `u` when the ideal holds `e.a` (`enabled`). The
image endpoint `img e u` maps ω to ω and `m` to `m - e.a j + e.b j`. Every successor of
an enabled member is below the image (`img_mem`), every point below the image is below
a successor (`img_dom`), and a disabled ideal has no enabled member (`not_enabled`).
`avoid_iff` is the avoid test on finite coordinates. An ideal inside a finite union of
ideals is inside one member (`single_dest`), because ideals are directed.

`lose_of_forward_closed` is the generic soundness rule: a family that avoids every seed
and is closed under every enabled edge lies in `Lose`. It uses no hypothesis on the
source. The guard stays present in the closure condition.

The checker `checkB` reads a list of records `(w, u)`. It tests Initial (a record at `v`
holds `q`), Avoid (no record holds a seed of its control) and Closed (each enabled image
is below one record at the target). `checkB_iff` states that the test holds exactly when
the record family `fam` meets the three semantic conditions with the guard
present. `checkB_sound` gives `¬ Win` on every source. Completeness is not claimed here.

The pin `thmC` is the source: one control, seed `(2,2)`, two loops
that consume `(2,1)` and produce `(4,0)` and `(0,4)`. The records `(1,ω)`, `(3,1)` and
`(ω,0)` pass at `(2,1)` (`thmC_accept`); the list without `(3,1)` and the list with
`(3,2)` fail (`thmC_reject`). So `(2,1)` loses (`thmC_lose`). No complexity claim is
made.
-/

namespace Minerva.Experiments.FutureEvidence.VectorIdealList

open VectorBoxInvariant VectorWidthBound

variable {d : Nat}

/-! ## Endpoints and membership -/

/-- An ideal endpoint; `none` is ω. -/
abbrev Endpoint (d : Nat) := Fin d → Option Nat

/-- A marking coordinate is below an endpoint coordinate. -/
def okI : Option Nat → Nat → Prop
  | none, _ => True
  | some m, n => n ≤ m

instance decOkI : ∀ o n, Decidable (okI o n)
  | none, _ => isTrue trivial
  | some m, n => inferInstanceAs (Decidable (n ≤ m))

/-- The marking `x` lies in the ideal below `u`. -/
def memI (u : Endpoint d) (x : Vec d) : Prop := ∀ j, okI (u j) (x j)

instance decMemI (u : Endpoint d) (x : Vec d) : Decidable (memI u x) :=
  inferInstanceAs (Decidable (∀ j, okI (u j) (x j)))

instance decLE (x y : Vec d) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (∀ j, x j ≤ y j))

/-- An endpoint coordinate is below another endpoint coordinate. -/
def leO : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some m, some m' => m ≤ m'

instance decLeO : ∀ o o', Decidable (leO o o')
  | none, none => isTrue trivial
  | some _, none => isTrue trivial
  | none, some _ => isFalse id
  | some m, some m' => inferInstanceAs (Decidable (m ≤ m'))

/-- Inclusion of ideals, stated on endpoints. -/
def leI (u u' : Endpoint d) : Prop := ∀ j, leO (u j) (u' j)

instance decLeI (u u' : Endpoint d) : Decidable (leI u u') :=
  inferInstanceAs (Decidable (∀ j, leO (u j) (u' j)))

/-- The ideal holds the consume vector of `e`. -/
def enabled {n : Nat} (e : Edge n d) (u : Endpoint d) : Prop := memI u e.a

instance decEnabled {n : Nat} (e : Edge n d) (u : Endpoint d) : Decidable (enabled e u) :=
  inferInstanceAs (Decidable (memI u e.a))

/-- The image endpoint of `e`: `ω ↦ ω` and `m ↦ m - e.a j + e.b j`. -/
def img {n : Nat} (e : Edge n d) (u : Endpoint d) : Endpoint d :=
  fun j => (u j).map fun m => m - e.a j + e.b j

theorem memI_iff {u : Endpoint d} {x : Vec d} :
    memI u x ↔ ∀ j m, u j = some m → x j ≤ m := by
  refine ⟨fun h j m hu => ?_, fun h j => ?_⟩
  · have hj := h j
    rw [hu] at hj
    exact hj
  · cases hu : u j with
    | none => trivial
    | some m => exact h j m hu

/-- Ideals are downward closed. -/
theorem memI_mono {u : Endpoint d} {x y : Vec d} (h : memI u x) (le : y ≤ x) : memI u y :=
  fun j => by
    have hj := h j
    cases hu : u j with
    | none => trivial
    | some m =>
      rw [hu] at hj
      exact le_trans (le j) hj

private theorem memI_zero (u : Endpoint d) : memI u 0 := fun j => by
  cases u j with
  | none => trivial
  | some m => exact Nat.zero_le m

/-- The coordinatewise maximum. -/
def vjoin (x y : Vec d) : Vec d := fun j => max (x j) (y j)

/-- Ideals are closed under the coordinatewise maximum. -/
theorem memI_vjoin {u : Endpoint d} {x y : Vec d} (hx : memI u x) (hy : memI u y) :
    memI u (vjoin x y) := fun j => by
  have h1 := hx j
  have h2 := hy j
  cases hu : u j with
  | none => trivial
  | some m =>
    rw [hu] at h1 h2
    exact Nat.max_le.2 ⟨h1, h2⟩

/-- Inclusion of ideals is the endpoint order. -/
theorem leI_iff {u u' : Endpoint d} : (∀ x, memI u x → memI u' x) ↔ leI u u' := by
  constructor
  · intro h j
    let top : Vec d := fun i => (u i).getD ((u' i).getD 0 + 1)
    have mem : memI u top := fun i => by
      show okI (u i) ((u i).getD ((u' i).getD 0 + 1))
      cases u i with
      | none => trivial
      | some m => exact Nat.le_refl m
    have hj : okI (u' j) ((u j).getD ((u' j).getD 0 + 1)) := h top mem j
    revert hj
    cases u j <;> cases u' j <;> simp [okI, leO]
  · intro le x hx j
    have h1 := le j
    have h2 := hx j
    revert h1 h2
    cases u j <;> cases u' j <;> simp only [okI, leO] <;> intros <;> first | trivial | contradiction | omega

/-! ## The image endpoint -/

/-- (i) The successor of a member that enables `e` lies below the image. -/
theorem img_mem {n : Nat} {e : Edge n d} {u : Endpoint d} {x : Vec d} (hx : memI u x)
    (guard : e.a ≤ x) : memI (img e u) (x - e.a + e.b) := fun j => by
  have h1 := hx j
  have h2 : e.a j ≤ x j := guard j
  show okI ((u j).map fun m => m - e.a j + e.b j) (x j - e.a j + e.b j)
  revert h1
  cases u j <;> simp only [okI, Option.map] <;> intros <;> first | trivial | omega

/-- (ii) When `e` is enabled, every point below the image is below a successor. -/
theorem img_dom {n : Nat} {e : Edge n d} {u : Endpoint d} (en : enabled e u) {y : Vec d}
    (hy : memI (img e u) y) : ∃ x, memI u x ∧ e.a ≤ x ∧ y ≤ x - e.a + e.b := by
  refine ⟨fun j => (u j).getD (y j + e.a j), fun j => ?_, fun j => ?_, fun j => ?_⟩
  · show okI (u j) ((u j).getD (y j + e.a j))
    cases u j with
    | none => trivial
    | some m => exact Nat.le_refl m
  · have h := en j
    show e.a j ≤ (u j).getD (y j + e.a j)
    revert h
    cases u j <;> simp only [okI, Option.getD] <;> intros <;> first | trivial | omega
  · have h := hy j
    show y j ≤ (u j).getD (y j + e.a j) - e.a j + e.b j
    change okI ((u j).map fun m => m - e.a j + e.b j) (y j) at h
    revert h
    cases u j <;> simp only [okI, Option.map, Option.getD] <;> intros <;> first | trivial | omega

/-- (iii) A disabled ideal has no member that enables `e`. -/
theorem not_enabled {n : Nat} {e : Edge n d} {u : Endpoint d} (h : ¬ enabled e u)
    {x : Vec d} (hx : memI u x) : ¬ e.a ≤ x := fun le => h (memI_mono hx le)

/-- The avoid test: a seed is below a member exactly when it is below `u` on the finite
coordinates. -/
theorem avoid_iff {u : Endpoint d} {s : Vec d} :
    (∃ x, memI u x ∧ s ≤ x) ↔ ∀ j m, u j = some m → s j ≤ m :=
  ⟨fun ⟨_, hx, le⟩ => memI_iff.1 (memI_mono hx le), fun h => ⟨s, memI_iff.2 h, le_rfl⟩⟩

/-! ## Single destination -/

private theorem escape {u : Endpoint d} :
    ∀ L : List (Endpoint d), (∀ u' ∈ L, ¬ leI u u') →
      ∃ z, memI u z ∧ ∀ u' ∈ L, ¬ memI u' z
  | [], _ => ⟨0, memI_zero u, fun _ h => nomatch h⟩
  | a :: L, h => by
    obtain ⟨z, hz, out⟩ := escape L fun u' m => h u' (List.mem_cons_of_mem _ m)
    obtain ⟨x, hx, hax⟩ : ∃ x, memI u x ∧ ¬ memI a x := by
      by_contra hn
      exact h a List.mem_cons_self (leI_iff.1 fun x hx => by
        by_contra hax
        exact hn ⟨x, hx, hax⟩)
    refine ⟨vjoin z x, memI_vjoin hz hx, fun u' m hm => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact hax (memI_mono hm fun j => Nat.le_max_right _ _)
    · exact out u' m (memI_mono hm fun j => Nat.le_max_left _ _)

/-- An ideal inside a finite union of ideals lies inside one member. -/
theorem single_dest {u : Endpoint d} (L : List (Endpoint d))
    (h : ∀ x, memI u x → ∃ u' ∈ L, memI u' x) : ∃ u' ∈ L, leI u u' := by
  by_contra hn
  obtain ⟨z, hz, out⟩ := escape L fun u' m le => hn ⟨u', m, le⟩
  obtain ⟨u', m, hm⟩ := h z hz
  exact out u' m hm

/-! ## Generic soundness -/

variable {S : Source d}

/-- A family that avoids every seed and is closed under every enabled edge lies in the
losing sets. No hypothesis on the source is used. -/
theorem lose_of_forward_closed {F : Fin S.n → Set (Vec d)}
    (avoid : ∀ v, ∀ s ∈ S.seeds v, ∀ x ∈ F v, ¬ s ≤ x)
    (closed : ∀ e ∈ S.edges, ∀ x ∈ F e.src, e.a ≤ x → x - e.a + e.b ∈ F e.dst) :
    ∀ v, F v ⊆ Lose S v := by
  intro v x hx ⟨f, path, s, mem, le⟩
  have key : ∀ {c}, Relation.ReflTransGen (Step S) (v, x) c → c.2 ∈ F c.1 := by
    intro c p
    induction p with
    | refl => exact hx
    | tail _ step ih =>
      obtain ⟨e, he, src, guard, rfl⟩ := step
      exact closed e he _ (src ▸ ih) guard
  exact avoid f.1 s mem f.2 (key path) le

/-! ## The checker -/

variable (S) in
/-- The family of a record list: at `w`, the union of the ideals of the records at `w`. -/
def fam (R : List (Fin S.n × Endpoint d)) (w : Fin S.n) : Set (Vec d) :=
  {x | ∃ u, (w, u) ∈ R ∧ memI u x}

variable (S) in
/-- Initial, Avoid and Closed on an explicit record list. -/
def checkB (R : List (Fin S.n × Endpoint d)) (v : Fin S.n) (q : Vec d) : Bool :=
  decide ((∃ r ∈ R, r.1 = v ∧ memI r.2 q) ∧ (∀ r ∈ R, ∀ s ∈ S.seeds r.1, ¬ memI r.2 s) ∧
    ∀ r ∈ R, ∀ e ∈ S.edges, e.src = r.1 → enabled e r.2 →
      ∃ r' ∈ R, r'.1 = e.dst ∧ leI (img e r.2) r'.2)

/-- The checker accepts exactly when the record family holds `q`, avoids every seed and
is closed under every enabled edge. -/
theorem checkB_iff (R : List (Fin S.n × Endpoint d)) (v : Fin S.n) (q : Vec d) :
    checkB S R v q = true ↔
      (q ∈ fam S R v ∧ (∀ w, ∀ s ∈ S.seeds w, ∀ x ∈ fam S R w, ¬ s ≤ x) ∧
        ∀ e ∈ S.edges, ∀ x ∈ fam S R e.src, e.a ≤ x → x - e.a + e.b ∈ fam S R e.dst) := by
  rw [checkB, decide_eq_true_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun ⟨r, m, hv, hq⟩ => ⟨r.2, hv ▸ m, hq⟩, fun ⟨u, m, hq⟩ => ⟨_, m, rfl, hq⟩⟩
  · constructor
    · intro h w s hs x ⟨u, m, hx⟩ le
      exact h _ m s hs (memI_mono hx le)
    · intro h r m s hs hu
      exact h r.1 s hs s ⟨r.2, m, hu⟩ le_rfl
  · constructor
    · intro h e he x ⟨u, m, hx⟩ guard
      obtain ⟨r', m', dst, le⟩ := h _ m e he rfl (memI_mono hx guard)
      exact ⟨r'.2, dst ▸ m', leI_iff.2 le _ (img_mem hx guard)⟩
    · intro h r m e he src en
      let L := R.filterMap fun r' => if r'.1 = e.dst then some r'.2 else none
      have cover : ∀ y, memI (img e r.2) y → ∃ u' ∈ L, memI u' y := by
        intro y hy
        obtain ⟨x, hx, guard, le⟩ := img_dom en hy
        obtain ⟨u', m', hu'⟩ := h e he x ⟨r.2, src ▸ m, hx⟩ guard
        exact ⟨u', List.mem_filterMap.2 ⟨_, m', by simp⟩, memI_mono hu' le⟩
      obtain ⟨u', m', le⟩ := single_dest L cover
      obtain ⟨r', mr, hr⟩ := List.mem_filterMap.1 m'
      by_cases hd : r'.1 = e.dst
      · simp only [hd, if_true, Option.some.injEq] at hr
        exact ⟨r', mr, hd, hr ▸ le⟩
      · simp only [hd, if_false, reduceCtorEq] at hr

/-- An accepted record list proves that the query loses, on every source. -/
theorem checkB_sound {R : List (Fin S.n × Endpoint d)} {v : Fin S.n} {q : Vec d}
    (h : checkB S R v q = true) : ¬ Win S v q := by
  obtain ⟨init, avoid, closed⟩ := (checkB_iff R v q).1 h
  exact lose_of_forward_closed avoid closed v init

/-! ## The pin: Theorem C -/

/-- An endpoint with two coordinates. -/
def ep2 (a b : Option Nat) : Endpoint 2 := fun k => if k.val = 0 then a else b

/-- Theorem C: one control, seed `(2,2)`, two loops that consume `(2,1)` and
produce `(4,0)` and `(0,4)`. -/
abbrev thmC : Source 2 :=
  ⟨1, [⟨0, 0, vec2 2 1, vec2 4 0⟩, ⟨0, 0, vec2 2 1, vec2 0 4⟩], fun _ => [vec2 2 2]⟩

/-- The losing ideals `(1,ω)`, `(3,1)` and `(ω,0)`. -/
def thmCRecords : List (Fin thmC.n × Endpoint 2) :=
  [(0, ep2 (some 1) none), (0, ep2 (some 3) (some 1)), (0, ep2 none (some 0))]

theorem thmC_accept : checkB thmC thmCRecords 0 (vec2 2 1) = true := by decide

/-- Without `(3,1)` Initial fails; with `(3,2)` Avoid fails. -/
theorem thmC_reject :
    checkB thmC [(0, ep2 (some 1) none), (0, ep2 none (some 0))] 0 (vec2 2 1) = false ∧
      checkB thmC [(0, ep2 (some 1) none), (0, ep2 (some 3) (some 2)),
        (0, ep2 none (some 0))] 0 (vec2 2 1) = false := by decide

theorem thmC_lose : ¬ Win thmC 0 (vec2 2 1) := checkB_sound thmC_accept

end Minerva.Experiments.FutureEvidence.VectorIdealList

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.Endpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.Endpoint

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.okI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.okI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decOkI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decOkI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.memI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.memI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decMemI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decMemI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decLE' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decLE

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.leO' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.leO

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decLeO' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decLeO

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.leI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.leI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decLeI' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decLeI

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.enabled

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.decEnabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.decEnabled

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.img' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.img

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.memI_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.memI_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.memI_mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.memI_mono

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.vjoin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.vjoin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.memI_vjoin' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.memI_vjoin

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.leI_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.leI_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.img_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.img_mem

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.img_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.img_dom

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.not_enabled' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.not_enabled

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.avoid_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.avoid_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.single_dest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.single_dest

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.lose_of_forward_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.lose_of_forward_closed

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.fam' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.fam

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.checkB' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.checkB

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.checkB_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.checkB_iff

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.checkB_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.checkB_sound

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.ep2' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.ep2

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.thmC' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.thmC

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.thmCRecords' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.thmCRecords

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_accept' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_accept

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_reject' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_reject

/-- info: 'Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_lose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.VectorIdealList.thmC_lose
