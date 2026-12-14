import MinervaOrder.ContextualHistory
import MinervaOrder.NameConstraints
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Log

/-!
# Complete idle probes and query-independent summaries

One pending input suffices to distinguish fixed-subject activation histories.
The realization may depend on the compared pair; the archived summary may not.
-/

namespace MinervaOrder.CommunicationHistory.Contextual

variable {E Name : Type*} [DecidableEq E] [DecidableEq Name] [Fintype E]

def channelHead (subject : E → Name) (word : List E) (name : Name) : Option E :=
  HistoryFibers.first word (Finset.univ.filter fun e => subject e = name)

def probe (name : Name) : Context (Fin 0) (Fin 1) Name where
  outputSubject := Fin.elim0
  inputSubject _ := name

@[simp] theorem probe_heads (subject : E → Name) (word : List E) (name : Name) (i : Fin 1) :
    heads subject (probe name) word i = channelHead subject word name := by
  simp [heads, Seeded, probe, channelHead, partners]

def IdleEquivalent (subject : E → Name) (left right : List E) : Prop :=
  ∀ o i (context : Context (Fin o) (Fin i) Name),
    (assembly subject context).replay left (assembly subject context).initial =
      (assembly subject context).replay right (assembly subject context).initial

theorem idle_iff_channels (subject : E → Name) (left right : List E)
    (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (sameEvents : left.toFinset = right.toFinset) :
    IdleEquivalent subject left right ↔ channelHead subject left = channelHead subject right := by
  constructor
  · intro same
    funext name
    have records := same 0 1 (probe name)
    rw [replay_record subject _ left leftUnique, replay_record subject _ right rightUnique] at records
    have equal := (record_eq_iff_heads subject (probe name) left right sameEvents).mp
      (congrArg Prod.snd (Option.some.inj records))
    simpa using congrFun equal (0 : Fin 1)
  · intro channels o i context
    rw [replay_record subject _ left leftUnique, replay_record subject _ right rightUnique]
    apply congrArg some
    apply Prod.ext sameEvents
    apply (record_eq_iff_heads subject context left right sameEvents).mpr
    funext input
    simp only [heads]
    split
    · rfl
    · exact congrFun channels (context.inputSubject input)

theorem channels_iff_source_probes (subject : E → Name) (left right : List E) :
    channelHead subject left = channelHead subject right ↔
      ∀ e, channelHead subject left (subject e) = channelHead subject right (subject e) := by
  constructor
  · exact fun same e => congrFun same (subject e)
  · intro same
    funext name
    by_cases present : ∃ e, subject e = name
    · obtain ⟨e, rfl⟩ := present
      exact same e
    · have empty : (Finset.univ.filter fun e => subject e = name) = ∅ := by
        simp only [Finset.filter_eq_empty_iff]
        exact fun e _ he => present ⟨e, he⟩
      have emptyHead (word : List E) : HistoryFibers.first word ∅ = none := by
        simp [HistoryFibers.first, List.find?_eq_none]
      simp only [channelHead, empty, emptyHead]

theorem singleton_cutoff (subject : E → Name) (left right : List E)
    (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (sameEvents : left.toFinset = right.toFinset) :
    ¬IdleEquivalent subject left right ↔
      ∃ e, (assembly subject (probe (subject e))).replay left
          (assembly subject (probe (subject e))).initial ≠
        (assembly subject (probe (subject e))).replay right
          (assembly subject (probe (subject e))).initial := by
  rw [idle_iff_channels subject left right leftUnique rightUnique sameEvents,
    channels_iff_source_probes]
  simp only [not_forall]
  apply exists_congr
  intro e
  rw [replay_record subject _ left leftUnique, replay_record subject _ right rightUnique]
  simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, sameEvents, true_and,
    record_eq_iff_heads subject _ left right sameEvents, funext_iff, probe_heads]
  simp

theorem distinct_channels_compress (subject : E → Name) (separated : Function.Injective subject)
    (left right : List E) (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (sameEvents : left.toFinset = right.toFinset) : IdleEquivalent subject left right := by
  apply (idle_iff_channels subject left right leftUnique rightUnique sameEvents).mpr
  apply (channels_iff_source_probes subject left right).mpr
  intro e
  have family : (Finset.univ.filter fun a => subject a = subject e) = {e} := by
    ext a
    simp [separated.eq_iff]
  have first_singleton (word : List E) : HistoryFibers.first word {e} =
      if e ∈ word then some e else none := by
    induction word with
    | nil => simp [HistoryFibers.first]
    | cons a rest ih =>
        by_cases same : a = e
        · simp [HistoryFibers.first, same]
        · simp only [HistoryFibers.first, Finset.mem_singleton] at ih
          simp [HistoryFibers.first, same, Ne.symm same, ih]
  have membership : e ∈ left ↔ e ∈ right := by
    simpa using (show e ∈ left.toFinset ↔ e ∈ right.toFinset from by rw [sameEvents])
  simp only [channelHead, family, first_singleton, membership]

omit [DecidableEq Name] [Fintype E] in
theorem pair_heads_determine (left right : List E) (unique : left.Nodup)
    (permutation : left.Perm right)
    (same : ∀ a ∈ left, ∀ b ∈ left,
      HistoryFibers.first left {a, b} = HistoryFibers.first right {a, b}) : left = right := by
  induction left generalizing right with
  | nil => simpa using permutation
  | cons a tail ih =>
      cases right with
      | nil => have := permutation.length_eq; simp at this
      | cons b rest =>
          have hb : b ∈ a :: tail := permutation.mem_iff.mpr List.mem_cons_self
          have equal : a = b := by
            simpa [HistoryFibers.first] using same a List.mem_cons_self b hb
          subst b
          apply congrArg (List.cons a)
          apply ih rest unique.tail permutation.cons_inv
          intro x hx y hy
          have hax : a ≠ x := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ hx)
          have hay : a ≠ y := fun eq => (List.nodup_cons.mp unique).1 (eq.symm ▸ hy)
          simpa [HistoryFibers.first, hax, hay] using
            same x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)

def isolate (a b : E) (e : E) : E := if e = a ∨ e = b then a else e

@[simp] theorem isolate_family (a b : E) :
    (Finset.univ.filter fun e => isolate a b e = a) = {a, b} := by
  ext e
  by_cases ha : e = a <;> by_cases hb : e = b <;> simp [isolate, ha, hb]

omit [DecidableEq E] [DecidableEq Name] [Fintype E] in
theorem discrete_realization (subject : E → Name) :
    (NameConstraints.World.discrete E).Refines (NameConstraints.World.realized subject) := by
  exact ⟨fun _ _ equal => congrArg subject equal, fun _ _ impossible => False.elim impossible⟩

def ExactProbeDecoder {Summary : Type*} (world : NameConstraints.World E)
    (summarize : List E → Summary)
    (decode : (subject : E → E) → (name : E) → Summary →
      Option (Ledger (assembly subject (probe name)))) : Prop :=
  (∀ word subject name, world.Refines (NameConstraints.World.realized subject) →
    decode subject name (summarize word) =
      ((assembly subject (probe name)).replay word
        (assembly subject (probe name)).initial).map Prod.snd) ∧
  (∀ word subject name, ¬world.Refines (NameConstraints.World.realized subject) →
    decode subject name (summarize word) = none)

noncomputable def wordDecoder (world : NameConstraints.World E) (subject : E → E)
    (name : E) (word : List E) : Option (Ledger (assembly subject (probe name))) := by
  classical
  exact if world.Refines (NameConstraints.World.realized subject) then
    ((assembly subject (probe name)).replay word (assembly subject (probe name)).initial).map Prod.snd
  else none

theorem word_decoder_exact (world : NameConstraints.World E) :
    ExactProbeDecoder world id (wordDecoder world) := by
  constructor <;> intro word subject name lawful <;> simp [wordDecoder, lawful]

theorem decoder_invalid_iff {Summary : Type*} (world : NameConstraints.World E)
    (summarize : List E → Summary)
    (decode : (subject : E → E) → (name : E) → Summary →
      Option (Ledger (assembly subject (probe name))))
    (faithful : ExactProbeDecoder world summarize decode)
    (word : List E) (subject : E → E) (name : E) :
    decode subject name (summarize word) = none ↔
      ¬(world.Refines (NameConstraints.World.realized subject) ∧ word.Nodup) := by
  by_cases lawful : world.Refines (NameConstraints.World.realized subject)
  · rw [faithful.1 word subject name lawful]
    simp [replay_invalid_iff, lawful]
  · simp [faithful.2 word subject name lawful, lawful]

omit [DecidableEq E] [DecidableEq Name] [Fintype E] in
theorem realization_preserves_distinctions (world : NameConstraints.World E) (subject : E → Name)
    (lawful : world.Refines (NameConstraints.World.realized subject)) {a b : E}
    (distinct : world.apart a b) : subject a ≠ subject b := lawful.2 distinct

theorem realized_separation_compresses (fixed subject : E → Name)
    (separated : Function.Injective fixed)
    (lawful : (NameConstraints.World.realized fixed).Refines (NameConstraints.World.realized subject))
    (left right : List E) (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (sameEvents : left.toFinset = right.toFinset) : IdleEquivalent subject left right := by
  apply distinct_channels_compress subject _ left right leftUnique rightUnique sameEvents
  intro a b equal
  by_contra different
  exact lawful.2 (fun same => different (separated same)) equal

theorem summary_injective {Summary : Type*} (summarize : List E → Summary)
    (decode : (subject : E → E) → (name : E) → Summary →
      Option (Ledger (assembly subject (probe name))))
    (faithful : ExactProbeDecoder (NameConstraints.World.discrete E) summarize decode)
    (left right : List E) (unique : left.Nodup) (permutation : left.Perm right)
    (equal : summarize left = summarize right) : left = right := by
  apply pair_heads_determine left right unique permutation
  intro a _ b _
  have response := congrArg (decode (isolate a b) a) equal
  rw [faithful.1 left _ _ (discrete_realization _),
    faithful.1 right _ _ (discrete_realization _),
    replay_record _ _ left unique, replay_record _ _ right (permutation.nodup_iff.mp unique)] at response
  have records : record (isolate a b) (probe a) left = record (isolate a b) (probe a) right :=
    Option.some.inj response
  have sameEvents := List.toFinset_eq_of_perm left right permutation
  have headEqual := (record_eq_iff_heads _ _ left right sameEvents).mp records
  simpa [channelHead] using congrFun headEqual (0 : Fin 1)

theorem summary_cardinality {Summary : Type*} [DecidableEq Summary]
    (summarize : List E → Summary)
    (decode : (subject : E → E) → (name : E) → Summary →
      Option (Ledger (assembly subject (probe name))))
    (faithful : ExactProbeDecoder (NameConstraints.World.discrete E) summarize decode)
    (reference : List E) (unique : reference.Nodup) :
    (reference.permutations.toFinset.image summarize).card = reference.length.factorial := by
  rw [Finset.card_image_iff.mpr, List.toFinset_card_of_nodup (List.nodup_permutations reference unique),
    List.length_permutations]
  intro left hl right hr equal
  have lp := List.mem_permutations.mp (List.mem_toFinset.mp hl)
  have rp := List.mem_permutations.mp (List.mem_toFinset.mp hr)
  exact summary_injective summarize decode faithful left right (lp.nodup_iff.mpr unique)
    (lp.trans rp.symm) equal

theorem summary_capacity {Summary : Type*} [DecidableEq Summary] [Fintype Summary]
    (summarize : List E → Summary)
    (decode : (subject : E → E) → (name : E) → Summary →
      Option (Ledger (assembly subject (probe name))))
    (faithful : ExactProbeDecoder (NameConstraints.World.discrete E) summarize decode)
    (reference : List E) (unique : reference.Nodup) :
    reference.length.factorial ≤ Fintype.card Summary := by
  rw [← summary_cardinality summarize decode faithful reference unique]
  exact Finset.card_le_univ _

theorem summary_bits (bits : ℕ) (summarize : List E → Fin (2 ^ bits))
    (decode : (subject : E → E) → (name : E) → Fin (2 ^ bits) →
      Option (Ledger (assembly subject (probe name))))
    (faithful : ExactProbeDecoder (NameConstraints.World.discrete E) summarize decode)
    (reference : List E) (unique : reference.Nodup) :
    Nat.clog 2 reference.length.factorial ≤ bits := by
  apply Nat.clog_le_of_le_pow
  simpa using summary_capacity summarize decode faithful reference unique

end MinervaOrder.CommunicationHistory.Contextual

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.probe_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.probe_heads

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.idle_iff_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.idle_iff_channels

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.channels_iff_source_probes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.channels_iff_source_probes

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.singleton_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.singleton_cutoff

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.distinct_channels_compress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.distinct_channels_compress

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.pair_heads_determine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.pair_heads_determine

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.isolate_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.isolate_family

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.discrete_realization' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.discrete_realization

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.word_decoder_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.word_decoder_exact

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.realization_preserves_distinctions' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.realization_preserves_distinctions

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.realized_separation_compresses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.realized_separation_compresses

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.summary_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.summary_injective

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.summary_cardinality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.summary_cardinality

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.summary_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.summary_capacity

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.summary_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.summary_bits

/-- info: 'MinervaOrder.CommunicationHistory.Contextual.decoder_invalid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Contextual.decoder_invalid_iff
