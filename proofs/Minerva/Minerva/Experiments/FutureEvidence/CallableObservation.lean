import Mathlib.Data.Set.Image

/-!
# Coverage for closed dependent clients

Selection supplies one total section before execution. A closed client fixes the common
initial state and observation type. Its only access to the section is through typed queries.
Each execution records the ordered argument/reply pairs, including repeated queries.

A bound can hold on a class of profiles even when other profiles use longer paths. Forward
coverage replays whole bounded runs. Reverse coverage replays the prefix that determines
whether the next query is possible.
-/

namespace Minerva.Experiments.FutureEvidence.CallableObservation

universe u v w z

abbrev Profile {α : Type u} (D : α → Type v) := (a : α) → D a

/-- A closed dialogue whose continuation receives the reply in the queried fibre. -/
inductive Client {α : Type u} (D : α → Type v) (R : Type w) : Type (max u v w) where
  | done (value : R)
  | ask (argument : α) (next : D argument → Client D R)

abbrev Observation {α : Type u} (D : α → Type v) (R : Type w) := List (Sigma D) × R

variable {α : Type u} {D : α → Type v} {R : Type w} {S : Type z} {k : Nat}

def Client.bind : Client D R → (R → Client D S) → Client D S
  | .done value, next => next value
  | .ask a resume, next => .ask a (fun reply => (resume reply).bind next)

def run : Client D R → Profile D → Observation D R
  | .done value, _ => ([], value)
  | .ask a next, f =>
    let reply := f a
    let tail := run (next reply) f
    (⟨a, reply⟩ :: tail.1, tail.2)

theorem run_bind (client : Client D R) (next : R → Client D S) (f : Profile D) :
    run (client.bind next) f =
      let first := run client f
      let last := run (next first.2) f
      (first.1 ++ last.1, last.2) := by
  induction client with
  | done value => rfl
  | ask a resume ih => simp only [Client.bind, run, ih (f a), List.cons_append]

def arguments (observation : Observation D R) : List α :=
  observation.1.map Sigma.fst

def AgreesOn (f g : Profile D) (as : List α) : Prop :=
  ∀ a ∈ as, f a = g a

/-- Agreement on the executed path reproduces the full typed transcript and return. -/
theorem run_eq_of_agree (client : Client D R) (f g : Profile D)
    (agree : AgreesOn f g (arguments (run client f))) :
    run client f = run client g := by
  induction client with
  | done value => rfl
  | ask a next ih =>
    have first : f a = g a := agree a List.mem_cons_self
    have tail := ih (f a) (fun b hb => agree b (List.mem_cons_of_mem a hb))
    simp only [run, ← first, tail]

/-- The first `k` replies determine the first `k` rows and the optional next argument. -/
theorem prefix_and_next_eq_of_agree (client : Client D R) (f g : Profile D) (k : Nat)
    (agree : AgreesOn f g ((arguments (run client f)).take k)) :
    (run client f).1.take k = (run client g).1.take k ∧
      (arguments (run client f))[k]? = (arguments (run client g))[k]? := by
  induction client generalizing k with
  | done value => simp only [run, arguments, and_self]
  | ask a next ih =>
    cases k with
    | zero => simp only [run, arguments, List.take_zero, List.map_cons, List.getElem?_cons_zero,
        and_self]
    | succ k =>
      have first : f a = g a := agree a List.mem_cons_self
      have tail := ih (f a) k (fun b hb => agree b (List.mem_cons_of_mem a hb))
      simp only [run, ← first, List.take_succ_cons, arguments, List.map_cons,
        List.getElem?_cons_succ]
      exact ⟨congrArg (List.cons ⟨a, f a⟩) tail.1, tail.2⟩

/-- One target witness must agree on the entire argument list. -/
def Covers (k : Nat) (F G : Set (Profile D)) : Prop :=
  ∀ f ∈ F, ∀ as : List α, as.length ≤ k → ∃ g ∈ G, AgreesOn f g as

def BoundedOn (client : Client D R) (k : Nat) (F : Set (Profile D)) : Prop :=
  ∀ f ∈ F, (run client f).1.length ≤ k

def returns (client : Client D R) (F : Set (Profile D)) : Set R :=
  (fun f => (run client f).2) '' F

theorem covers_of_subset {F G : Set (Profile D)} (sub : F ⊆ G) : Covers k F G :=
  fun f hf _ _ => ⟨f, sub hf, fun _ _ => rfl⟩

theorem covers_zero_iff (F G : Set (Profile D)) :
    Covers 0 F G ↔ (F.Nonempty → G.Nonempty) := by
  constructor
  · rintro cover ⟨f, hf⟩
    obtain ⟨g, hg, _⟩ := cover f hf [] (Nat.le_refl 0)
    exact ⟨g, hg⟩
  · intro nonempty f hf as short
    obtain ⟨g, hg⟩ := nonempty ⟨f, hf⟩
    cases as with
    | nil => exact ⟨g, hg, fun _ member => (List.not_mem_nil member).elim⟩
    | cons => exact (Nat.not_succ_le_zero _ short).elim

theorem covers_empty_iff (F : Set (Profile D)) : Covers k F ∅ ↔ F = ∅ := by
  constructor
  · intro cover
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨g, hg, _⟩ := cover f hf [] (Nat.zero_le _)
    exact hg
  · rintro rfl f hf
    exact hf.elim

/-- A bound on the source class suffices for forward inclusion of complete observations. -/
theorem observations_subset {client : Client D R} {F G : Set (Profile D)}
    (bound : BoundedOn client k F) (cover : Covers k F G) :
    run client '' F ⊆ run client '' G := by
  rintro _ ⟨f, hf, rfl⟩
  have short : (arguments (run client f)).length ≤ k := by
    simpa only [arguments, List.length_map] using bound f hf
  obtain ⟨g, hg, agree⟩ := cover f hf _ short
  exact ⟨g, hg, (run_eq_of_agree client f g agree).symm⟩

theorem returns_subset {client : Client D R} {F G : Set (Profile D)}
    (bound : BoundedOn client k F) (cover : Covers k F G) :
    returns client F ⊆ returns client G := by
  rintro _ ⟨f, hf, rfl⟩
  have hit : run client f ∈ run client '' G := observations_subset bound cover ⟨f, hf, rfl⟩
  obtain ⟨g, hg, same⟩ := hit
  exact ⟨g, hg, congrArg Prod.snd same⟩

/-- Match the replies to the first `k` queries of each target run in the source class.
The source bound then rules out a further query. -/
theorem boundedOn_of_reverse_cover {client : Client D R} {F G : Set (Profile D)}
    (bound : BoundedOn client k F) (reverse : Covers k G F) :
    BoundedOn client k G := by
  intro g hg
  obtain ⟨f, hf, agree⟩ := reverse g hg _ (List.length_take_le k (arguments (run client g)))
  have short : (arguments (run client f)).length ≤ k := by
    simpa only [arguments, List.length_map] using bound f hf
  have next := (prefix_and_next_eq_of_agree client g f k agree).2
  rw [List.getElem?_eq_none short] at next
  simpa only [arguments, List.length_map] using List.getElem?_eq_none_iff.mp next

theorem boundedOn_and_observations_eq {client : Client D R} {F G : Set (Profile D)}
    (bound : BoundedOn client k F) (forward : Covers k F G) (reverse : Covers k G F) :
    BoundedOn client k G ∧ run client '' F = run client '' G := by
  have target := boundedOn_of_reverse_cover bound reverse
  exact ⟨target, Set.Subset.antisymm (observations_subset bound forward)
    (observations_subset target reverse)⟩

/-- A dependent table test compares each reply with the expected value in its own fibre. -/
def matchTable [∀ a, DecidableEq (D a)] : List (Sigma D) → Client D Bool
  | [] => .done true
  | ⟨a, expected⟩ :: rows =>
    .ask a (fun reply => if expected = reply then matchTable rows else .done false)

theorem matchTable_length_le [∀ a, DecidableEq (D a)] (rows : List (Sigma D)) (f : Profile D) :
    (run (matchTable rows) f).1.length ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons row rows ih =>
    obtain ⟨a, expected⟩ := row
    by_cases first : expected = f a
    · simpa only [matchTable, run, if_pos first, List.length_cons] using Nat.succ_le_succ ih
    · simpa only [matchTable, run, if_neg first, List.length_cons, List.length_nil] using
        Nat.succ_le_succ (Nat.zero_le rows.length)

theorem matchTable_correct [∀ a, DecidableEq (D a)] (rows : List (Sigma D)) (f : Profile D) :
    (run (matchTable rows) f).2 = true ↔ ∀ row ∈ rows, row.2 = f row.1 := by
  induction rows with
  | nil => simp [matchTable, run]
  | cons row rows ih =>
    obtain ⟨a, expected⟩ := row
    by_cases first : expected = f a <;> simp [matchTable, run, first, ih]

/-- The bounded table-test family already characterizes directional coverage. -/
theorem table_returns_subset_iff [∀ a, DecidableEq (D a)] (F G : Set (Profile D)) (k : Nat) :
    (∀ rows : List (Sigma D), rows.length ≤ k →
      returns (matchTable rows) F ⊆ returns (matchTable rows) G) ↔ Covers k F G := by
  constructor
  · intro included f hf as short
    let rows : List (Sigma D) := as.map (fun a => ⟨a, f a⟩)
    have shortRows : rows.length ≤ k := by simpa only [rows, List.length_map] using short
    have accepted : true ∈ returns (matchTable rows) F := by
      refine ⟨f, hf, (matchTable_correct rows f).mpr ?_⟩
      intro row member
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
      rfl
    obtain ⟨g, hg, yes⟩ := included rows shortRows accepted
    refine ⟨g, hg, fun a ha => ?_⟩
    exact (matchTable_correct rows g).mp yes ⟨a, f a⟩ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro cover rows short
    exact returns_subset (fun f _ => Nat.le_trans (matchTable_length_le rows f) short) cover

/-- Exact Boolean reflection for the uniformly bounded semantic clients. A source language
can use this argument when it supplies the typed table tests at the stated budget. -/
theorem boolean_inclusion_iff [∀ a, DecidableEq (D a)] (F G : Set (Profile D)) (k : Nat) :
    (∀ client : Client D Bool, BoundedOn client k Set.univ →
      returns client F ⊆ returns client G) ↔ Covers k F G := by
  constructor
  · intro included
    apply (table_returns_subset_iff F G k).mp
    intro rows short
    exact included (matchTable rows) (fun f _ => Nat.le_trans (matchTable_length_le rows f) short)
  · intro cover client bound
    exact returns_subset (fun f _ => bound f (Set.mem_univ _)) cover

/-- A certificate fixes the return of `f` among profiles in the admitted universe `U`. -/
def Certificate (behavior : Profile D → R) (U : Set (Profile D)) (f : Profile D)
    (as : List α) : Prop :=
  ∀ g ∈ U, AgreesOn f g as → behavior g = behavior f

def badResults (behavior : Profile D → R) (U : Set (Profile D)) (f : Profile D) :
    Set (Profile D) :=
  {g | g ∈ U ∧ behavior g ≠ behavior f}

theorem badResults_counterexample {behavior : Profile D → R} {U : Set (Profile D)}
    {f : Profile D}
    (missing : ¬ ∃ as : List α, as.length ≤ k ∧ Certificate behavior U f as) :
    Covers k {f} (badResults behavior U f) ∧ behavior f ∉ behavior '' badResults behavior U f := by
  constructor
  · intro p hp as short
    rw [Set.mem_singleton_iff] at hp
    subst p
    by_contra absent
    apply missing
    refine ⟨as, short, fun g hg agree => ?_⟩
    by_contra different
    exact absent ⟨g, ⟨hg, different⟩, agree⟩
  · rintro ⟨g, hg, equal⟩
    exact hg.2 equal

theorem behavior_image_subset_of_certificates {behavior : Profile D → R} {U F G : Set (Profile D)}
    (certificates : ∀ f ∈ U, ∃ as : List α, as.length ≤ k ∧ Certificate behavior U f as)
    (source : F ⊆ U) (target : G ⊆ U) (cover : Covers k F G) :
    behavior '' F ⊆ behavior '' G := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨as, short, cert⟩ := certificates f (source hf)
  obtain ⟨g, hg, agrees⟩ := cover f hf as short
  exact ⟨g, hg, cert g (target hg) agrees⟩

/-- A fixed budget preserves possible returns under coverage for all subclasses of `U`
exactly when each profile in `U` has a certificate at that budget. -/
theorem preserves_behavior_iff_certificates (behavior : Profile D → R) (U : Set (Profile D))
    (k : Nat) :
    (∀ ⦃F G : Set (Profile D)⦄, F ⊆ U → G ⊆ U → Covers k F G →
      behavior '' F ⊆ behavior '' G) ↔
      (∀ f ∈ U, ∃ as : List α, as.length ≤ k ∧ Certificate behavior U f as) := by
  constructor
  · intro preserved f hf
    by_contra missing
    obtain ⟨cover, absent⟩ := badResults_counterexample missing
    exact absent (preserved (Set.singleton_subset_iff.mpr hf) (fun _ hg => hg.1) cover
      ⟨f, Set.mem_singleton f, rfl⟩)
  · intro certificates F G source target cover
    exact behavior_image_subset_of_certificates certificates source target cover

end Minerva.Experiments.FutureEvidence.CallableObservation

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Profile' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Profile

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Client' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Client

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Observation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Observation

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Client.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Client.bind

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.run

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.run_bind' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.run_bind

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.arguments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.arguments

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.AgreesOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.AgreesOn

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.run_eq_of_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.run_eq_of_agree

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.prefix_and_next_eq_of_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.prefix_and_next_eq_of_agree

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Covers

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.BoundedOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.BoundedOn

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.returns' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.returns

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.covers_of_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.covers_of_subset

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.covers_zero_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.covers_zero_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.covers_empty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.covers_empty_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.observations_subset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.observations_subset

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.returns_subset' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.returns_subset

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.boundedOn_of_reverse_cover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.boundedOn_of_reverse_cover

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.boundedOn_and_observations_eq' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.boundedOn_and_observations_eq

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.matchTable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.matchTable

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.matchTable_length_le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.matchTable_length_le

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.matchTable_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.matchTable_correct

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.table_returns_subset_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.table_returns_subset_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.boolean_inclusion_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.boolean_inclusion_iff

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.Certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.Certificate

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.badResults' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.badResults

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.badResults_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.badResults_counterexample

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.behavior_image_subset_of_certificates' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.behavior_image_subset_of_certificates

/-- info: 'Minerva.Experiments.FutureEvidence.CallableObservation.preserves_behavior_iff_certificates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.CallableObservation.preserves_behavior_iff_certificates
