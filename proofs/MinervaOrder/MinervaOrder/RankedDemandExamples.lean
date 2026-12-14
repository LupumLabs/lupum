import MinervaOrder.RankedDemand

/-!
# Ranked-demand separators

Parameterized repair admits actual disabling. Frozen demand gives a nonconstant
completion, including seeds already above demand. The Boolean separator retains
persistence and confluence while crossing a fixed upper bound.
-/

namespace MinervaOrder.RankedDemand.Examples

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

/-- The driver repairs the inhibited first coordinate at its terminal height. -/
def repaired (H : ℕ) : Net ![1, H] := fun s =>
  ⟨![max (s.1 0) (if s.1 1 = 0 ∨ s.1 1 = H then 1 else 0), min (s.1 1 + 1) H], by
    intro i
    fin_cases i
    · change max (s.1 0) (if s.1 1 = 0 ∨ s.1 1 = H then 1 else 0) ≤ 1
      have hx : s.1 0 ≤ 1 := s.2 0
      split_ifs <;> omega
    · simp⟩

def repairDemand (H : ℕ) : Net ![1, H] := fun _ => ⟨![1, H], le_rfl⟩

theorem repaired_certificate (H : ℕ) : Certificate (repaired H) (repairDemand H) ![1, 0] where
  inflationary s := by
    intro i
    have hy : s.1 1 ≤ H := s.2 1
    fin_cases i <;> simp [repaired]
    exact hy
  support s i he := by
    fin_cases i
    · simp [Enabled, repaired, Deficit, repairDemand] at he ⊢
      split_ifs at he <;> omega
    · simp [Enabled, repaired, Deficit, repairDemand] at he ⊢
      omega
  descent s i hd hn := by
    fin_cases i
    · refine ⟨1, by decide, ?_⟩
      have hy : s.1 1 ≤ H := s.2 1
      simp [Enabled, repaired, Deficit, repairDemand] at hd hn ⊢
      split_ifs at hn <;> omega
    · simp [Enabled, repaired, Deficit, repairDemand] at hd hn
      omega

theorem repairDemand_monotone (H : ℕ) : Monotone (repairDemand H) := fun _ _ _ => le_rfl

theorem repaired_leastClosure (H : ℕ) (s : Box ![1, H]) :
    LeastClosure (unit (repaired H)) s :=
  (repaired_certificate H).leastClosure (repairDemand_monotone H) s

theorem repaired_completion (H : ℕ) (s : Box ![1, H]) :
    ((repaired_certificate H).completion (repairDemand_monotone H)).endpoint s =
      repairDemand H s := by
  let c := repaired_certificate H
  let C := c.completion (repairDemand_monotone H)
  apply le_antisymm (show C.endpoint s ≤ repairDemand H s from (C.endpoint s).2)
  exact (c.fixed_iff _).mp ((commonFixed_unit_iff c.inflationary _).mp (C.commonFixed s))

/-- One driver step inhibits work for every height at least two. -/
theorem repaired_not_persistent {H : ℕ} (hH : 2 ≤ H) :
    ¬Persistent (repaired H) (fun _ => True) := by
  let s : Box ![1, H] := ⟨![0, 0], by intro i; fin_cases i <;> simp⟩
  have hx : Enabled (repaired H) s 0 := by simp [Enabled, repaired, s]
  have hy : Enabled (repaired H) s 1 := by simp [Enabled, repaired, s]; omega
  intro hp
  have he := hp s trivial 0 1 (by decide) hx hy
  have hn : 1 ≠ H := by omega
  simp [Enabled, repaired, fire, s, hn] at he

/-- `eager` releases immediately; otherwise the driver gates repair. Imports stay frozen. -/
def imported (H K : ℕ) (eager : Bool) : Net ![K, H, K] := fun s =>
  ⟨![if eager = true ∨ s.1 1 = 0 ∨ s.1 1 = H then max (s.1 0) (s.1 2) else s.1 0,
      min (s.1 1 + 1) H, s.1 2], by
    intro i
    fin_cases i
    · change (if eager = true ∨ s.1 1 = 0 ∨ s.1 1 = H then
        max (s.1 0) (s.1 2) else s.1 0) ≤ K
      split_ifs
      · exact max_le (s.2 0) (s.2 2)
      · exact s.2 0
    · exact min_le_right _ _
    · exact s.2 2⟩

def importedDemand (H K : ℕ) : Net ![K, H, K] := fun s =>
  ⟨![s.1 2, H, 0], by intro i; fin_cases i <;> simp; exact s.2 2⟩

theorem imported_certificate (H K : ℕ) (eager : Bool) :
    Certificate (imported H K eager) (importedDemand H K) ![1, 0, 0] where
  inflationary s := by
    intro i
    have hy : s.1 1 ≤ H := s.2 1
    fin_cases i <;> simp [imported]
    · split_ifs <;> omega
    · exact hy
  support s i he := by
    fin_cases i <;> simp [Enabled, imported, Deficit, importedDemand] at he ⊢
    · split_ifs at he <;> omega
    · omega
  descent s i hd hn := by
    fin_cases i
    · refine ⟨1, by decide, ?_⟩
      have hy : s.1 1 ≤ H := s.2 1
      simp [Enabled, imported, Deficit, importedDemand] at hd hn ⊢
      split_ifs at hn <;> omega
    · simp [Enabled, imported, Deficit, importedDemand] at hd hn
      omega
    · simp [Deficit, importedDemand] at hd

theorem importedDemand_monotone (H K : ℕ) : Monotone (importedDemand H K) := by
  intro a b hab i
  fin_cases i <;> simp [importedDemand]
  exact hab 2

def importedEndpoint {H K : ℕ} (s : Box ![K, H, K]) : Box ![K, H, K] :=
  ⟨![max (s.1 0) (s.1 2), H, s.1 2], by
    intro i
    fin_cases i <;> simp
    · exact ⟨s.2 0, s.2 2⟩
    · exact s.2 2⟩

/-- The formula includes `x > p`; no seed is normalized down to demand. -/
theorem imported_completion (H K : ℕ) (eager : Bool) (s : Box ![K, H, K]) :
    ((imported_certificate H K eager).completion (importedDemand_monotone H K)).endpoint s =
      importedEndpoint s := by
  let c := imported_certificate H K eager
  apply LeastCommonFixed.unique (Completion.least _ s)
  refine ⟨(commonFixed_unit_iff c.inflationary _).mpr ((c.fixed_iff _).mpr ?_), ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [importedDemand, importedEndpoint]
  · intro i
    fin_cases i <;> simp [importedEndpoint]
    exact s.2 1
  · intro z hsz hz
    have hd := (c.fixed_iff z).mp ((commonFixed_unit_iff c.inflationary z).mp hz)
    intro i
    fin_cases i <;> simp [importedEndpoint]
    · exact ⟨hsz 0, (hsz 2).trans (hd 0)⟩
    · exact hd 1
    · exact hsz 2

theorem imported_same_completion (H K : ℕ) :
    ((imported_certificate H K false).completion (importedDemand_monotone H K)).endpoint =
      ((imported_certificate H K true).completion (importedDemand_monotone H K)).endpoint :=
  Certificate.same_demand_completion _ _ (importedDemand_monotone H K)

/-- The two guards actually differ at an interior driver state. -/
theorem imported_different_actions {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) :
    unit (imported H K false) ≠ unit (imported H K true) := by
  let s : Box ![K, H, K] := ⟨![0, 1, 1], by intro i; fin_cases i <;> simp <;> omega⟩
  have hn : ¬Enabled (imported H K false) s 0 := by
    simp [Enabled, imported, s]; omega
  have he : Enabled (imported H K true) s 0 := by simp [Enabled, imported, s]
  intro heq
  have heq' := congrFun (congrFun heq 0) s
  rw [unit_of_not_enabled hn, unit_of_enabled he] at heq'
  have hv := congrArg (fun x : Box ![K, H, K] => x.1 0) heq'
  simp [fire, s] at hv

/-- An inert import can block a smaller fixed upper bound without creating a fork. -/
def separator : Net ![1, 1] := fun s =>
  ⟨![max (s.1 0) (1 - s.1 1), s.1 1], by
    intro i
    fin_cases i <;> simp
    · exact s.2 0
    · exact s.2 1⟩

theorem separator_inflationary : Inflationary separator := by
  intro s i
  fin_cases i <;> simp [separator]

theorem separator_persistent : Persistent separator (fun _ => True) := by
  intro s _ i j hij hi hj
  have only_first : ∀ k, Enabled separator s k → k = 0 := by
    intro k hk
    fin_cases k
    · rfl
    · exact False.elim ((lt_irrefl (s.1 1)) hk)
  exact False.elim (hij ((only_first i hi).trans (only_first j hj).symm))

theorem separator_confluent (s : Box ![1, 1]) :
    LocalConfluentOn (unit separator) (Reachable (unit separator) s) :=
  localConfluent_of_persistent (fun x _ => separator_persistent x trivial)

theorem separator_not_barrier : ¬Barrier (unit separator) := by
  let a : Box ![1, 1] := ⟨![0, 0], by decide⟩
  let z : Box ![1, 1] := ⟨![0, 1], by decide⟩
  intro hb
  have hu := hb a z (by decide) (by decide) 0 0
  exact (by decide : ¬(unit separator 0 a).1 0 ≤ z.1 0) hu

theorem separator_no_certificate {d : Net ![1, 1]} {rank : Fin 2 → ℕ} (hd : Monotone d) :
    ¬Certificate separator d rank := fun c => separator_not_barrier (c.barrier hd)

/-- Both terminal states have driver value one, but an action can overshoot the lesser one. -/
def terminalShape : Net ![1, 1] := fun s =>
  ⟨![max (s.1 0) (1 - s.1 1), 1], by
    intro i
    fin_cases i <;> simp
    exact s.2 0⟩

theorem terminalShape_fixed_iff (s : Box ![1, 1]) : terminalShape s = s ↔ s.1 1 = 1 := by
  constructor
  · intro hs
    exact (congrArg (fun x : Box ![1, 1] => x.1 1) hs).symm
  · intro hs
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [terminalShape, hs]

def boxMeet {ι : Type*} {h : ι → ℕ} (a b : Box h) : Box h :=
  ⟨fun i => min (a.1 i) (b.1 i), fun i => (min_le_left _ _).trans (a.2 i)⟩

theorem terminalShape_meet_closed {a b : Box ![1, 1]}
    (ha : terminalShape a = a) (hb : terminalShape b = b) :
    terminalShape (boxMeet a b) = boxMeet a b := by
  apply (terminalShape_fixed_iff _).mpr
  change min (a.1 1) (b.1 1) = 1
  rw [(terminalShape_fixed_iff a).mp ha, (terminalShape_fixed_iff b).mp hb]
  rfl

theorem terminalShape_not_barrier : ¬Barrier (unit terminalShape) := by
  let a : Box ![1, 1] := ⟨![0, 0], by decide⟩
  let z : Box ![1, 1] := ⟨![0, 1], by decide⟩
  intro hb
  have hu := hb a z (by decide) (by decide) 0 0
  exact (by decide : ¬(unit terminalShape 0 a).1 0 ≤ z.1 0) hu

end MinervaOrder.RankedDemand.Examples

/-- info: 'MinervaOrder.RankedDemand.Examples.repaired_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.repaired_certificate

/-- info: 'MinervaOrder.RankedDemand.Examples.repairDemand_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.repairDemand_monotone

/-- info: 'MinervaOrder.RankedDemand.Examples.repaired_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.repaired_leastClosure

/-- info: 'MinervaOrder.RankedDemand.Examples.repaired_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.repaired_completion

/-- info: 'MinervaOrder.RankedDemand.Examples.repaired_not_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.repaired_not_persistent

/-- info: 'MinervaOrder.RankedDemand.Examples.imported_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.imported_certificate

/-- info: 'MinervaOrder.RankedDemand.Examples.importedDemand_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.importedDemand_monotone

/-- info: 'MinervaOrder.RankedDemand.Examples.imported_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.imported_completion

/-- info: 'MinervaOrder.RankedDemand.Examples.imported_same_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.imported_same_completion

/-- info: 'MinervaOrder.RankedDemand.Examples.imported_different_actions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.imported_different_actions

/-- info: 'MinervaOrder.RankedDemand.Examples.separator_inflationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.separator_inflationary

/-- info: 'MinervaOrder.RankedDemand.Examples.separator_persistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.separator_persistent

/-- info: 'MinervaOrder.RankedDemand.Examples.separator_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.separator_confluent

/-- info: 'MinervaOrder.RankedDemand.Examples.separator_not_barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.separator_not_barrier

/-- info: 'MinervaOrder.RankedDemand.Examples.separator_no_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.separator_no_certificate

/-- info: 'MinervaOrder.RankedDemand.Examples.terminalShape_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.terminalShape_fixed_iff

/-- info: 'MinervaOrder.RankedDemand.Examples.terminalShape_meet_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.terminalShape_meet_closed

/-- info: 'MinervaOrder.RankedDemand.Examples.terminalShape_not_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Examples.terminalShape_not_barrier
