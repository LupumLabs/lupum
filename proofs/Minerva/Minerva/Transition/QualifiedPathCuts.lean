import Minerva.Transition.PathCutFeasibility

/-! # Exact inference for finite unary cut domains

A fixed checkpoint profile can qualify any subset of occurrence boundaries
at each cut. Domains are explicit finite sets. Adjacent legs use the same
monotone, inflationary horizons as the interval solver.

This reference implementation scans the previous reachable set for each
candidate at the next layer. For domains `Dᵢ` and reachable sets `Rᵢ`, forward
propagation uses O(|Dᵢ| (|Rᵢ₋₁| + 1)) coordinate operations and at most
|Dᵢ| horizon queries per edge. Reconstruction scans each saved set linearly
and reverses the chosen cuts. The saved sets contain Σᵢ |Rᵢ| coordinates.
The costs of supplying the domains and evaluating the horizons are additional.
Each domain describes qualification at its own coordinate on the same fixed
occurrence word and checkpoint profile.
-/

namespace Minerva.Transition.QualifiedPathCuts

open PathCutFeasibility (Cut Horizon)

variable {n : Nat}

abbrev Domain (n : Nat) := Finset (Cut n)

/-- The greatest member of the previous reachable set at most `y`. -/
def predecessor (reachable : Domain n) (y : Cut n) : Option (Cut n) :=
  (reachable.filter (· ≤ y)).max

theorem predecessor_spec {reachable : Domain n} {x y : Cut n}
    (found : predecessor reachable y = some x) :
    x ∈ reachable ∧ x ≤ y ∧ ∀ z ∈ reachable, z ≤ y → z ≤ x := by
  have greatest : (reachable.filter (· ≤ y)).max = (x : WithBot (Cut n)) := found
  obtain ⟨mem, le⟩ := Finset.mem_filter.mp (Finset.mem_of_max greatest)
  exact ⟨mem, le, fun z hz hzy => Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hz, hzy⟩) greatest⟩

/-- Monotonicity makes the greatest candidate predecessor sufficient. -/
theorem predecessor_allows_iff (edge : Horizon n) (reachable : Domain n) (y : Cut n) :
    (∃ x ∈ reachable, edge.Allows x y) ↔
      ∃ x, predecessor reachable y = some x ∧ y ≤ edge.limit x := by
  constructor
  · rintro ⟨x, mem, xy, cost⟩
    have candidate : x ∈ reachable.filter (· ≤ y) := Finset.mem_filter.mpr ⟨mem, xy⟩
    obtain ⟨p, greatest⟩ := Finset.max_of_mem candidate
    have found : predecessor reachable y = some p := greatest
    have hp := (predecessor_spec found).2.2 x mem xy
    exact ⟨p, found, cost.trans (edge.monotone hp)⟩
  · rintro ⟨p, found, cost⟩
    obtain ⟨mem, py, _⟩ := predecessor_spec found
    exact ⟨p, mem, py, cost⟩

/-- Keep each exact domain member whose greatest predecessor reaches it. -/
def advance (edge : Horizon n) (reachable domain : Domain n) : Domain n :=
  domain.filter fun y => (predecessor reachable y).any fun x => decide (y ≤ edge.limit x)

private theorem mem_advance {edge : Horizon n} {reachable domain : Domain n} {y : Cut n} :
    y ∈ advance edge reachable domain ↔
      y ∈ domain ∧ ∃ x, predecessor reachable y = some x ∧ y ≤ edge.limit x := by
  cases found : predecessor reachable y <;> simp [advance, found]

theorem advance_exact {edge : Horizon n} {reachable domain : Domain n} {y : Cut n} :
    y ∈ advance edge reachable domain ↔ y ∈ domain ∧ ∃ x ∈ reachable, edge.Allows x y :=
  mem_advance.trans (and_congr_right fun _ => (predecessor_allows_iff edge reachable y).symm)

/-- One initial domain and one horizon and domain for each subsequent cut. -/
inductive Request (n : Nat) where
  | first (domain : Domain n)
  | next (pref : Request n) (edge : Horizon n) (domain : Domain n)

namespace Request

/-- Direct validity requires membership at each cut and legality of each
adjacent leg. Earlier cuts are listed nearest predecessor first. -/
inductive ValidThrough : Request n → Cut n → List (Cut n) → Prop where
  | first {d : Domain n} {x : Cut n} (mem : x ∈ d) :
      ValidThrough (.first d) x []
  | next {pref : Request n} {x y : Cut n} {earlier : List (Cut n)}
      {edge : Horizon n} {d : Domain n} (prior : ValidThrough pref x earlier)
      (pair : edge.Allows x y) (mem : y ∈ d) :
      ValidThrough (.next pref edge d) y (x :: earlier)

/-- The complete tuple lists the supplied request's cuts in source order. -/
def Valid (r : Request n) (cuts : List (Cut n)) : Prop :=
  ∃ y earlier, r.ValidThrough y earlier ∧ cuts = (y :: earlier).reverse

structure Frontier (n : Nat) where
  reached : Domain n
  earlier : List (Domain n)

/-- Save each exact reachable set for reconstruction. -/
def forward : Request n → Frontier n
  | .first d => ⟨d, []⟩
  | .next pref edge d =>
    let prior := pref.forward
    ⟨advance edge prior.reached d, prior.reached :: prior.earlier⟩

/-- Membership in the forward set is equivalent to having a valid prefix. -/
theorem forward_exact (r : Request n) (y : Cut n) :
    y ∈ r.forward.reached ↔ ∃ earlier, r.ValidThrough y earlier := by
  induction r generalizing y with
  | first d =>
    constructor
    · intro mem
      exact ⟨[], .first mem⟩
    · rintro ⟨_, valid⟩
      cases valid with
      | first mem => exact mem
  | next pref edge d ih =>
    change y ∈ advance edge pref.forward.reached d ↔ _
    rw [advance_exact]
    constructor
    · rintro ⟨mem, x, hx, pair⟩
      obtain ⟨earlier, valid⟩ := (ih x).mp hx
      exact ⟨x :: earlier, .next valid pair mem⟩
    · rintro ⟨_, valid⟩
      cases valid with
      | next prior pair mem => exact ⟨mem, _, (ih _).mpr ⟨_, prior⟩, pair⟩

/-- Walk the saved reachable sets from the last cut toward the first. -/
def predecessors : List (Domain n) → Cut n → Option (List (Cut n))
  | [], _ => some []
  | domain :: rest, y => do
    let x ← predecessor domain y
    let earlier ← predecessors rest x
    pure (x :: earlier)

/-- Reconstruction at any reachable endpoint succeeds and dominates the
earlier coordinates of any valid prefix ending at or below that endpoint. -/
theorem reconstruct {r : Request n} {y : Cut n} (hy : y ∈ r.forward.reached) :
    ∃ earlier, predecessors r.forward.earlier y = some earlier ∧
      r.ValidThrough y earlier ∧
      ∀ x prior, r.ValidThrough x prior → x ≤ y → List.Forall₂ (· ≤ ·) prior earlier := by
  induction r generalizing y with
  | first d =>
    refine ⟨[], rfl, .first hy, ?_⟩
    intro x prior valid _
    cases valid
    exact .nil
  | next pref edge d ih =>
    change y ∈ advance edge pref.forward.reached d at hy
    obtain ⟨mem, x, found, cost⟩ := mem_advance.mp hy
    obtain ⟨hx, xy, greatest⟩ := predecessor_spec found
    obtain ⟨earlier, restored, valid, prior_le⟩ := ih hx
    refine ⟨x :: earlier, ?_, .next valid ⟨xy, cost⟩ mem, ?_⟩
    · simp [forward, predecessors, found, restored]
    · intro z prior other zy
      cases other with
      | next before pair _ =>
        have qx := greatest _ ((forward_exact pref _).mpr ⟨_, before⟩) (pair.1.trans zy)
        exact .cons qx (prior_le _ _ before qx)

/-- Solve the supplied unary domains and horizons by reconstructing from the
greatest reachable endpoint. -/
def solve (r : Request n) : Option (List (Cut n)) := do
  let frontier := r.forward
  let y ← (frontier.reached.max : Option (Cut n))
  let earlier ← predecessors frontier.earlier y
  pure (y :: earlier).reverse

/-- A successful solve returns a valid tuple dominating every valid tuple
coordinate by coordinate. -/
theorem solve_greatest {r : Request n} {cuts : List (Cut n)} (solved : r.solve = some cuts) :
    r.Valid cuts ∧ ∀ other, r.Valid other → List.Forall₂ (· ≤ ·) other cuts := by
  cases hm : r.forward.reached.max with
  | bot =>
    have absent : (r.forward.reached.max : Option (Cut n)) = none := hm
    simp [solve, absent] at solved
  | coe y =>
    have found : (r.forward.reached.max : Option (Cut n)) = some y := hm
    obtain ⟨earlier, restored, valid, greatest⟩ := reconstruct (Finset.mem_of_max hm)
    have eq : (y :: earlier).reverse = cuts := by simpa [solve, found, restored] using solved
    subst cuts
    refine ⟨⟨y, earlier, valid, rfl⟩, ?_⟩
    rintro _ ⟨x, prior, other, rfl⟩
    have xy := Finset.le_max_of_eq ((forward_exact r x).mpr ⟨_, other⟩) hm
    exact List.forall₂_reverse_iff.mpr (.cons xy (greatest x prior other xy))

theorem solve_none_iff (r : Request n) : r.solve = none ↔ ¬ ∃ cuts, r.Valid cuts := by
  constructor
  · rintro empty ⟨_, y, earlier, valid, _⟩
    obtain ⟨z, last_max⟩ := Finset.max_of_mem ((forward_exact r y).mpr ⟨earlier, valid⟩)
    have hm : (r.forward.reached.max : Option (Cut n)) = some z := last_max
    obtain ⟨prior, restored, _, _⟩ := reconstruct (Finset.mem_of_max last_max)
    simp [solve, hm, restored] at empty
  · intro absent
    cases hs : r.solve with
    | none => rfl
    | some cuts => exact (absent ⟨cuts, (solve_greatest hs).1⟩).elim

def restrictFirst (r : Request n) (cut : Cut n) : Request n :=
  match r with
  | .first d => .first (d ∩ {cut})
  | .next pref edge d => .next (pref.restrictFirst cut) edge d

def restrictLast (r : Request n) (cut : Cut n) : Request n :=
  match r with
  | .first d => .first (d ∩ {cut})
  | .next pref edge d => .next pref edge (d ∩ {cut})

/-- Intersect both endpoint domains with their pins, even when they are the
same domain at degree zero. -/
def anchored (r : Request n) : Request n :=
  (r.restrictFirst 0).restrictLast (Fin.last n)

private theorem through_restrictFirst {r : Request n} {a y : Cut n} {earlier : List (Cut n)} :
    (r.restrictFirst a).ValidThrough y earlier ↔
      r.ValidThrough y earlier ∧ (y :: earlier).getLast? = some a := by
  induction r generalizing y earlier with
  | first d =>
    constructor
    · rintro ⟨mem⟩
      have hx : y ∈ d ∧ y = a := by simpa using mem
      exact ⟨.first hx.1, congrArg some hx.2⟩
    · rintro ⟨⟨mem⟩, pin⟩
      exact .first (by simpa using And.intro mem (Option.some.inj pin))
  | next pref edge d ih =>
    constructor
    · intro valid
      cases valid with
      | next prior pair mem =>
        obtain ⟨hp, first⟩ := ih.mp prior
        exact ⟨.next hp pair mem, by simpa only [List.getLast?_cons_cons] using first⟩
    · rintro ⟨valid, first⟩
      cases valid with
      | next prior pair mem =>
        exact .next (ih.mpr ⟨prior, by simpa only [List.getLast?_cons_cons] using first⟩) pair mem

private theorem through_restrictLast {r : Request n} {b y : Cut n} {earlier : List (Cut n)} :
    (r.restrictLast b).ValidThrough y earlier ↔ r.ValidThrough y earlier ∧ y = b := by
  cases r with
  | first d =>
    constructor
    · rintro ⟨mem⟩
      have hx : y ∈ d ∧ y = b := by simpa using mem
      exact ⟨.first hx.1, hx.2⟩
    · rintro ⟨⟨mem⟩, pin⟩
      exact .first (by simpa using And.intro mem pin)
  | next pref edge d =>
    constructor
    · intro valid
      cases valid with
      | next prior pair mem =>
        have hx : y ∈ d ∧ y = b := by simpa using mem
        exact ⟨.next prior pair hx.1, hx.2⟩
    · rintro ⟨valid, pin⟩
      cases valid with
      | next prior pair mem => exact .next prior pair (by simpa using And.intro mem pin)

/-- Endpoint pins preserve every original qualification. -/
theorem valid_anchored {r : Request n} {cuts : List (Cut n)} :
    r.anchored.Valid cuts ↔
      r.Valid cuts ∧ cuts.head? = some 0 ∧ cuts.getLast? = some (Fin.last n) := by
  constructor
  · rintro ⟨y, earlier, valid, rfl⟩
    obtain ⟨origin, rfl⟩ := through_restrictLast.mp valid
    obtain ⟨prior, first⟩ := through_restrictFirst.mp origin
    exact ⟨⟨_, _, prior, rfl⟩, by simpa only [List.head?_reverse] using first, by simp⟩
  · rintro ⟨⟨y, earlier, valid, rfl⟩, first, last⟩
    have hfirst : (y :: earlier).getLast? = some 0 := by
      simpa only [List.head?_reverse] using first
    have hlast : y = Fin.last n := by simpa using last
    exact ⟨_, _, through_restrictLast.mpr ⟨through_restrictFirst.mpr ⟨valid, hfirst⟩, hlast⟩, rfl⟩

/-- With no legs there is one supplied domain, and both pins still apply. -/
theorem valid_anchored_first {d : Domain n} {cuts : List (Cut n)} :
    (Request.first d).anchored.Valid cuts ↔ n = 0 ∧ 0 ∈ d ∧ cuts = [0] := by
  rw [valid_anchored]
  constructor
  · rintro ⟨⟨y, _, valid, rfl⟩, first, last⟩
    cases valid with
    | first mem =>
      have zero : y = 0 := by simpa using first
      have end_cut : y = Fin.last n := by simpa using last
      have length_zero : n = 0 := by simpa using congrArg Fin.val (end_cut.symm.trans zero)
      subst y
      exact ⟨length_zero, mem, rfl⟩
  · rintro ⟨rfl, mem, rfl⟩
    exact ⟨⟨0, [], .first mem, rfl⟩, rfl, rfl⟩

/-- The whole-word solver decides existence and returns the greatest tuple
among those satisfying the original qualifications and both pins. -/
theorem solve_anchored_spec (r : Request n) :
    match r.anchored.solve with
    | none => ¬ ∃ cuts, r.Valid cuts ∧ cuts.head? = some 0 ∧ cuts.getLast? = some (Fin.last n)
    | some cuts =>
      (r.Valid cuts ∧ cuts.head? = some 0 ∧ cuts.getLast? = some (Fin.last n)) ∧
        ∀ other, r.Valid other → other.head? = some 0 →
          other.getLast? = some (Fin.last n) → List.Forall₂ (· ≤ ·) other cuts := by
  cases hs : r.anchored.solve with
  | none =>
    rintro ⟨cuts, valid, first, last⟩
    exact (solve_none_iff _).mp hs ⟨cuts, valid_anchored.mpr ⟨valid, first, last⟩⟩
  | some cuts =>
    obtain ⟨valid, greatest⟩ := solve_greatest hs
    exact ⟨valid_anchored.mp valid, fun other h first last => greatest other
      (valid_anchored.mpr ⟨h, first, last⟩)⟩

end Request

end Minerva.Transition.QualifiedPathCuts

/-- info: 'Minerva.Transition.QualifiedPathCuts.predecessor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.predecessor

/-- info: 'Minerva.Transition.QualifiedPathCuts.predecessor_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.predecessor_spec

/-- info: 'Minerva.Transition.QualifiedPathCuts.predecessor_allows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.predecessor_allows_iff

/-- info: 'Minerva.Transition.QualifiedPathCuts.advance_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.advance_exact

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.forward_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.forward_exact

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.reconstruct

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.solve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.solve

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.solve_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.solve_greatest

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.solve_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.solve_none_iff

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.valid_anchored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.valid_anchored

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.valid_anchored_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.valid_anchored_first

/-- info: 'Minerva.Transition.QualifiedPathCuts.Request.solve_anchored_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.QualifiedPathCuts.Request.solve_anchored_spec
