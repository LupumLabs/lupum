import WolvesSpoor.Funs

/-! # Laws of the information-flow kernel

Proved directly over the Charon/Aeneas-extracted Rust functions in
`WolvesSpoor.Funs` (`engine/wolves/src/spoor.rs`, with the classification it
takes from `engine/wolves/src/capability.rs`). Complete proofs, standard
axioms only.
-/

open Aeneas Aeneas.Std Result
open wolves.capability wolves.flow

namespace WolvesSpoor.Proofs

set_option autoImplicit false

/-! ## Vocabulary over the generated functions -/

/-- `a` may flow to `b`: the generated `flows_to` returns `true`. -/
def Flows (a b : Spoor) : Prop :=
  Spoor.flows_to a b = ok true

/-- `c` admits `s`: the generated `admit` returns `Ok`. -/
def Admits (c : Clearance) (s : Spoor) : Prop :=
  Clearance.admit c s = ok (core.result.Result.Ok ())

/-- The trail after `Trail::raise` with each label of `seen` in order. -/
def observe (trail : Trail) (seen : List Spoor) : Result Trail :=
  seen.foldlM (fun t s => do let (_, t') ← Trail.raise t s; ok t') trail

/-- The label recorded by a trail that started at `floor` and then observed `seen` in order:
    `Trail::new`, one `Trail::raise` per label, `Trail::current`. -/
def recorded (floor : Spoor) (seen : List Spoor) : Result Spoor := do
  let start ← Trail.new floor
  let trail ← observe start seen
  Trail.impl.current trail

/-! ## Axes as ranks and bits -/

private def confRank : DataClassification → Nat
  | .Public => 0
  | .Internal => 1
  | .Confidential => 2
  | .Restricted => 3

private def integRank : Integrity → Nat
  | .Untrusted => 0
  | .Trusted => 1

/-- Highest confidentiality rank a reach lets through. -/
private def reachRank : Reach → Nat
  | .Local => 3
  | .External => 2

private def Within (a b : SourceSet) : Prop :=
  ∀ i : Nat, a.bv.getLsbD i = true → b.bv.getLsbD i = true

private def Apart (a b : SourceSet) : Prop :=
  ∀ i : Nat, a.bv.getLsbD i = true → b.bv.getLsbD i = false

private theorem confRank_inj {a b : DataClassification} (h : confRank a = confRank b) : a = b := by
  cases a <;> cases b <;> simp_all [confRank]

private theorem integRank_inj {a b : Integrity} (h : integRank a = integRank b) : a = b := by
  cases a <;> cases b <;> simp_all [integRank]

private theorem conf_cast (a : DataClassification) :
    (IScalar.hcast .U8 (read_discriminant a)).val = confRank a := by
  cases a <;> simp [confRank, read_discriminant, DataClassification.read_discriminant]

private theorem integ_cast (a : Integrity) :
    (IScalar.hcast .U8 (read_discriminant a)).val = integRank a := by
  cases a <;> simp [integRank, read_discriminant, Integrity.read_discriminant]

private theorem conf_cast_le (a b : DataClassification) :
    IScalar.hcast .U8 (read_discriminant a) ≤ IScalar.hcast .U8 (read_discriminant b) ↔
      confRank a ≤ confRank b := by
  rw [UScalar.le_equiv, conf_cast, conf_cast]

private theorem integ_cast_le (a b : Integrity) :
    IScalar.hcast .U8 (read_discriminant a) ≤ IScalar.hcast .U8 (read_discriminant b) ↔
      integRank a ≤ integRank b := by
  rw [UScalar.le_equiv, integ_cast, integ_cast]

private theorem within_iff (a b : SourceSet) : a &&& ~~~b = 0#u128 ↔ Within a b := by
  constructor
  · intro h i hi
    have hlt : i < 128 := BitVec.lt_of_getLsbD hi
    have hbit := congrArg (fun x : Std.U128 => x.bv.getLsbD i) h
    simpa [hi, hlt] using hbit
  · intro h
    rw [UScalar.eq_equiv_bv_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := h i
    cases hb : a.bv.getLsbD i <;> simp_all

private theorem within_antisymm {a b : SourceSet} (hab : Within a b) (hba : Within b a) :
    a = b := by
  rw [UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  exact Bool.eq_iff_iff.mpr ⟨hab i, hba i⟩

private theorem within_or (a b u : SourceSet) :
    Within (a ||| b) u ↔ Within a u ∧ Within b u := by
  simp only [Within, UScalar.bv_or, BitVec.getLsbD_or, Bool.or_eq_true]
  exact ⟨fun h => ⟨fun i ha => h i (.inl ha), fun i hb => h i (.inr hb)⟩,
    fun h i hab => hab.elim (h.1 i) (h.2 i)⟩

private theorem apart_or (s a b : SourceSet) :
    Apart s (a ||| b) ↔ Apart s a ∧ Apart s b := by
  simp only [Apart, UScalar.bv_or, BitVec.getLsbD_or, Bool.or_eq_false_iff]
  exact ⟨fun h => ⟨fun i hs => (h i hs).1, fun i hs => (h i hs).2⟩,
    fun h i hs => ⟨h.1 i hs, h.2 i hs⟩⟩

private theorem all_bits : SourceSet.ALL.bv = BitVec.allOnes 128 := by
  unfold SourceSet.ALL
  rfl

private theorem within_unbarred (s barred : SourceSet) :
    Within s (SourceSet.ALL &&& ~~~barred) ↔ Apart s barred := by
  simp only [Within, Apart, UScalar.bv_and, UScalar.bv_not, all_bits]
  refine forall_congr' fun i => forall_congr' fun hs => ?_
  have hlt : i < 128 := BitVec.lt_of_getLsbD hs
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hlt, decide_true,
    Bool.true_and, Bool.not_eq_true']

/-! ## Closed forms of the generated functions -/

private theorem flows_to_ok (a b : Spoor) :
    ∃ r, Spoor.flows_to a b = ok r ∧
      (r = true ↔ confRank a.confidentiality ≤ confRank b.confidentiality ∧
        integRank b.integrity ≤ integRank a.integrity ∧ Within a.sources b.sources) := by
  by_cases hc : confRank a.confidentiality ≤ confRank b.confidentiality <;>
    by_cases hi : integRank b.integrity ≤ integRank a.integrity <;>
    simp only [Spoor.flows_to, SourceSet.is_subset, lift, bind_tc_ok, conf_cast_le,
      integ_cast_le, ge_iff_le, hc, hi, ↓reduceIte, true_and, false_and] <;>
    exact ⟨_, rfl, by simp [within_iff]⟩

private theorem flows_iff (a b : Spoor) :
    Flows a b ↔ confRank a.confidentiality ≤ confRank b.confidentiality ∧
      integRank b.integrity ≤ integRank a.integrity ∧ Within a.sources b.sources := by
  obtain ⟨r, hr, hiff⟩ := flows_to_ok a b
  rw [Flows, hr, ← hiff]
  simp

private theorem join_ok (a b : Spoor) :
    ∃ j, Spoor.join a b = ok j ∧
      confRank j.confidentiality = max (confRank a.confidentiality) (confRank b.confidentiality) ∧
      integRank j.integrity = min (integRank a.integrity) (integRank b.integrity) ∧
      j.sources = a.sources ||| b.sources := by
  by_cases hc : confRank b.confidentiality ≤ confRank a.confidentiality <;>
    by_cases hi : integRank a.integrity ≤ integRank b.integrity <;>
    simp only [Spoor.join, SourceSet.union, lift, bind_tc_ok, conf_cast_le, integ_cast_le,
      ge_iff_le, hc, hi, ↓reduceIte] <;>
    exact ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, rfl⟩

private theorem conf_read (a : DataClassification) :
    a.read_discriminant = read_discriminant a :=
  rfl

private theorem strictest_ok (a b : DataClassification) :
    ∃ m, DataClassification.strictest_ceiling a b = ok m ∧
      confRank m = min (confRank a) (confRank b) := by
  by_cases h : confRank a ≤ confRank b <;>
    simp only [DataClassification.strictest_ceiling, conf_read, lift, bind_tc_ok, conf_cast_le, h,
      ↓reduceIte] <;>
    exact ⟨_, rfl, by omega⟩

private theorem ceiling_ok (c : Clearance) :
    ∃ top, Clearance.ceiling c = ok top ∧
      confRank top.confidentiality = min (confRank c.max_confidentiality) (reachRank c.reach) ∧
      top.integrity = c.min_integrity ∧
      top.sources = SourceSet.ALL &&& ~~~c.barred_sources := by
  obtain ⟨m, hm, hmr⟩ := strictest_ok c.max_confidentiality .Confidential
  cases hr : c.reach with
  | Local =>
    refine ⟨⟨c.max_confidentiality, c.min_integrity, _⟩, ?_, ?_, rfl, rfl⟩
    · simp [Clearance.ceiling, SourceSet.difference, lift, hr]
    · cases c.max_confidentiality <;> simp [confRank, reachRank]
  | External =>
    refine ⟨⟨m, c.min_integrity, _⟩, ?_, hmr, rfl, rfl⟩
    simp [Clearance.ceiling, SourceSet.difference, lift, hr, hm]

private theorem admit_ok (c : Clearance) (s top : Spoor) (hTop : Clearance.ceiling c = ok top) :
    (Flows s top → Clearance.admit c s = ok (core.result.Result.Ok ())) ∧
      (¬Flows s top →
        Clearance.admit c s = ok (core.result.Result.Err { spoor := s, clearance := c })) := by
  obtain ⟨r, hr, _⟩ := flows_to_ok s top
  cases r <;> simp [Flows, Clearance.admit, hTop, hr]

private theorem admits_iff_flows {c : Clearance} {top : Spoor}
    (hTop : Clearance.ceiling c = ok top) {s : Spoor} : Admits c s ↔ Flows s top := by
  obtain ⟨hYes, hNo⟩ := admit_ok c s top hTop
  by_cases h : Flows s top
  · exact ⟨fun _ => h, fun _ => hYes h⟩
  · simp [Admits, hNo h, h]

private theorem admits_iff (c : Clearance) (s : Spoor) :
    Admits c s ↔ confRank s.confidentiality ≤ confRank c.max_confidentiality ∧
      confRank s.confidentiality ≤ reachRank c.reach ∧
      integRank c.min_integrity ≤ integRank s.integrity ∧
      Apart s.sources c.barred_sources := by
  obtain ⟨top, hTop, hc, hi, hs⟩ := ceiling_ok c
  rw [admits_iff_flows hTop, flows_iff, hc, hi, hs, within_unbarred, Nat.le_min, and_assoc]

private theorem attenuate_ok (c x : Clearance) :
    ∃ d, Clearance.attenuate c x = ok d ∧ ∀ s, Admits d s ↔ Admits c s ∧ Admits x s := by
  obtain ⟨m, hm, hmr⟩ := strictest_ok c.max_confidentiality x.max_confidentiality
  have hd : ∃ d, Clearance.attenuate c x = ok d ∧
      confRank d.max_confidentiality =
        min (confRank c.max_confidentiality) (confRank x.max_confidentiality) ∧
      reachRank d.reach = min (reachRank c.reach) (reachRank x.reach) ∧
      integRank d.min_integrity =
        max (integRank c.min_integrity) (integRank x.min_integrity) ∧
      d.barred_sources = c.barred_sources ||| x.barred_sources := by
    by_cases hi : integRank x.min_integrity ≤ integRank c.min_integrity <;>
      cases hc : c.reach <;> cases hx : x.reach <;>
      simp only [Clearance.attenuate, SourceSet.union, lift, bind_tc_ok, integ_cast_le, ge_iff_le,
        hm, hi, hc, hx, ↓reduceIte, Bool.false_eq_true] <;>
      exact ⟨_, rfl, hmr, rfl, by dsimp only; omega, rfl⟩
  obtain ⟨d, hd, hc, hr, hi, hb⟩ := hd
  refine ⟨d, hd, fun s => ?_⟩
  simp only [admits_iff, hc, hr, hi, hb, apart_or, Nat.le_min, Nat.max_le]
  tauto

private theorem flows_trans {a b c : Spoor} (hab : Flows a b) (hbc : Flows b c) : Flows a c := by
  rw [flows_iff] at *
  exact ⟨hab.1.trans hbc.1, hbc.2.1.trans hab.2.1, fun i h => hbc.2.2 i (hab.2.2 i h)⟩

/-! ## The flow order -/

/-- `flows_to` always answers, and the relation it decides is reflexive, antisymmetric and
    transitive. -/
theorem flows_partial_order :
    (∀ a b, ∃ answer, Spoor.flows_to a b = ok answer) ∧
      (∀ a, Flows a a) ∧
      (∀ a b, Flows a b → Flows b a → a = b) ∧
      (∀ a b c, Flows a b → Flows b c → Flows a c) := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a b hab hba => ?_, fun _ _ _ => flows_trans⟩
  · obtain ⟨r, hr, _⟩ := flows_to_ok a b
    exact ⟨r, hr⟩
  · exact (flows_iff a a).mpr ⟨le_rfl, le_rfl, fun _ h => h⟩
  · rw [flows_iff] at hab hba
    obtain ⟨_, _, _⟩ := a
    obtain ⟨_, _, _⟩ := b
    obtain rfl := confRank_inj (Nat.le_antisymm hab.1 hba.1)
    obtain rfl := integRank_inj (Nat.le_antisymm hba.2.1 hab.2.1)
    obtain rfl := within_antisymm hab.2.2 hba.2.2
    rfl

/-- `join` always returns, and its result is the least label both operands flow to. -/
theorem join_is_lub (a b : Spoor) :
    ∃ j, Spoor.join a b = ok j ∧ Flows a j ∧ Flows b j ∧
      ∀ u, Flows a u → Flows b u → Flows j u := by
  obtain ⟨j, hj, hc, hi, hs⟩ := join_ok a b
  have hle : ∀ u, Flows j u ↔ Flows a u ∧ Flows b u := by
    intro u
    simp only [flows_iff, hc, hi, hs, within_or, Nat.max_le, Nat.le_min]
    tauto
  obtain ⟨ha, hb⟩ := (hle j).mp (flows_partial_order.2.1 j)
  exact ⟨j, hj, ha, hb, fun u hau hbu => (hle u).mpr ⟨hau, hbu⟩⟩

/-! ## Clearance -/

/-- A clearance admits a label exactly when the label flows to its ceiling. Otherwise `admit`
    refuses with that label and clearance. -/
theorem admit_iff_flows_ceiling (c : Clearance) (s : Spoor) :
    ∃ top, Clearance.ceiling c = ok top ∧
      (Admits c s ↔ Flows s top) ∧
      (¬Flows s top →
        Clearance.admit c s = ok (core.result.Result.Err { spoor := s, clearance := c })) := by
  obtain ⟨top, hTop, _⟩ := ceiling_ok c
  exact ⟨top, hTop, admits_iff_flows hTop, (admit_ok c s top hTop).2⟩

/-- Attenuating `c` by each clearance of `chain` in turn always returns, and the result admits
    exactly the labels that `c` and every clearance of the chain admit. Extending a chain can
    therefore only shrink what is admitted. -/
theorem attenuation_chain (c : Clearance) (chain : List Clearance) :
    ∃ d, chain.foldlM Clearance.attenuate c = ok d ∧
      ∀ s, Admits d s ↔ Admits c s ∧ ∀ x ∈ chain, Admits x s := by
  induction chain generalizing c with
  | nil => exact ⟨c, rfl, by simp⟩
  | cons x rest ih =>
    obtain ⟨c', hc', hAdm⟩ := attenuate_ok c x
    obtain ⟨d, hd, hRest⟩ := ih c'
    refine ⟨d, by simp only [List.foldlM_cons, hc', bind_tc_ok, hd], fun s => ?_⟩
    rw [hRest, hAdm, List.forall_mem_cons, and_assoc]

/-! ## Trails -/

private theorem raise_eq {trail : Trail} {s j : Spoor} (hj : Spoor.join trail.current s = ok j) :
    Trail.raise trail s = ok ({ before := trail.current, after := j }, { current := j }) := by
  simp only [Trail.raise, hj, bind_tc_ok]

private theorem observe_cons {trail : Trail} {s j : Spoor} (rest : List Spoor)
    (hj : Spoor.join trail.current s = ok j) :
    observe trail (s :: rest) = observe { current := j } rest := by
  simp only [observe, List.foldlM_cons, raise_eq hj, bind_tc_ok]
  rfl

private theorem observe_ok (trail : Trail) (seen : List Spoor) :
    ∃ after, observe trail seen = ok after ∧
      ∀ u, Flows after.current u ↔ Flows trail.current u ∧ ∀ s ∈ seen, Flows s u := by
  induction seen generalizing trail with
  | nil => exact ⟨trail, rfl, by simp⟩
  | cons s rest ih =>
    obtain ⟨j, hj, haj, hbj, hleast⟩ := join_is_lub trail.current s
    obtain ⟨after, hAfter, hRest⟩ := ih ⟨j⟩
    refine ⟨after, (observe_cons rest hj).trans hAfter, fun u => ?_⟩
    rw [hRest, List.forall_mem_cons, ← and_assoc]
    exact and_congr_left fun _ =>
      ⟨fun h => ⟨flows_trans haj h, flows_trans hbj h⟩, fun h => hleast u h.1 h.2⟩

private theorem recorded_ok (floor : Spoor) (seen : List Spoor) :
    ∃ label, recorded floor seen = ok label ∧
      ∀ u, Flows label u ↔ ∀ s ∈ floor :: seen, Flows s u := by
  obtain ⟨after, hAfter, hiff⟩ := observe_ok ⟨floor⟩ seen
  refine ⟨after.current, ?_, fun u => by rw [hiff, List.forall_mem_cons]⟩
  simp only [recorded, Trail.new, bind_tc_ok, hAfter, Trail.impl.current]

/-- A trail records the least upper bound of its floor and everything it observed. The floor
    counts: it is the label of whatever the session held at the start. -/
theorem trail_is_lub (floor : Spoor) (seen : List Spoor) :
    ∃ label, recorded floor seen = ok label ∧
      (∀ s ∈ floor :: seen, Flows s label) ∧
      ∀ u, (∀ s ∈ floor :: seen, Flows s u) → Flows label u := by
  obtain ⟨label, hLabel, hiff⟩ := recorded_ok floor seen
  exact ⟨label, hLabel, (hiff label).mp (flows_partial_order.2.1 label), fun u => (hiff u).mpr⟩

/-- Lending a `Raiser`, raising it with each label of `seen` and returning the borrow leaves the
    same trail as raising it directly, so the other trail theorems hold for both routes. -/
theorem raiser_raises_trail (trail : Trail) (seen : List Spoor) :
    (do
      let (lent, giveBack) ← Trail.raiser trail
      let raiser ← seen.foldlM
        (fun r s => do let (_, r', reborrow) ← Raiser.raise r s; ok (reborrow r')) lent
      ok (giveBack raiser)) = observe trail seen := by
  induction seen generalizing trail with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨j, hj, _⟩ := join_is_lub trail.current s
    have hStep : Raiser.raise ⟨trail⟩ s = ok (⟨trail.current, j⟩, ⟨⟨j⟩⟩, fun r => r) := by
      simp only [Raiser.raise, raise_eq hj, bind_tc_ok]
      rfl
    rw [observe_cons rest hj, ← ih]
    change (do let r ← List.foldlM _ (⟨trail⟩ : Raiser) (s :: rest); ok r.trail) = _
    rw [List.foldlM_cons, hStep]
    rfl

/-- After any history, an egress admits the trail's label exactly when it admits the floor and
    every label observed. -/
theorem admitted_covers_history (c : Clearance) (floor : Spoor) (seen : List Spoor) :
    ∃ label, recorded floor seen = ok label ∧
      (Admits c label ↔ ∀ s ∈ floor :: seen, Admits c s) := by
  obtain ⟨label, hLabel, hiff⟩ := recorded_ok floor seen
  obtain ⟨top, hTop, _⟩ := ceiling_ok c
  refine ⟨label, hLabel, ?_⟩
  simp only [admits_iff_flows hTop, hiff]

/-- Once the floor or any observation is `Restricted`, an egress refuses the trail's label if its
    ceiling is below `Restricted`, and in particular whenever its reach is `External`. -/
theorem restricted_never_leaves (c : Clearance) (top floor : Spoor) (seen : List Spoor)
    (hTop : Clearance.ceiling c = ok top)
    (hBelow : c.reach = Reach.External ∨
      top.confidentiality ≠ DataClassification.Restricted)
    (hSeen : ∃ s ∈ floor :: seen, s.confidentiality = DataClassification.Restricted) :
    ∃ label, recorded floor seen = ok label ∧
      Clearance.admit c label =
        ok (core.result.Result.Err { spoor := label, clearance := c }) := by
  obtain ⟨label, hLabel, hiff⟩ := recorded_ok floor seen
  refine ⟨label, hLabel, (admit_ok c label top hTop).2 fun hFlow => ?_⟩
  obtain ⟨s, hs, hr⟩ := hSeen
  have hle := ((flows_iff s top).mp ((hiff top).mp hFlow s hs)).1
  obtain ⟨top', hTop', hRank, _⟩ := ceiling_ok c
  obtain rfl : top = top' := by simpa [hTop] using hTop'
  rcases hBelow with hExt | hNe
  · rw [hr, hRank, hExt] at hle
    simp [confRank, reachRank] at hle
  · rw [hr] at hle
    cases ht : top.confidentiality <;> simp_all [confRank]

end WolvesSpoor.Proofs

/-! ## Exact standard-axiom guards -/

/-- info: 'WolvesSpoor.Proofs.flows_partial_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.flows_partial_order

/-- info: 'WolvesSpoor.Proofs.join_is_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.join_is_lub

/-- info: 'WolvesSpoor.Proofs.admit_iff_flows_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.admit_iff_flows_ceiling

/-- info: 'WolvesSpoor.Proofs.attenuation_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.attenuation_chain

/-- info: 'WolvesSpoor.Proofs.trail_is_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.trail_is_lub

/-- info: 'WolvesSpoor.Proofs.raiser_raises_trail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.raiser_raises_trail

/-- info: 'WolvesSpoor.Proofs.admitted_covers_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.admitted_covers_history

/-- info: 'WolvesSpoor.Proofs.restricted_never_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WolvesSpoor.Proofs.restricted_never_leaves
