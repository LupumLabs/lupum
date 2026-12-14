import MinervaOrder.CommunicationHistory
import MinervaOrder.HistoryFibers
import Mathlib.Data.Finset.Option

/-!
# Physical orders of a fixed communication configuration

Selected endpoints have unique consumers. Their births and explicit prerequisites
therefore determine enabledness. Strict precedence retains impossible self
dependencies; diagnostic head arcs may use nonstrict precedence separately.
Physical exchanges need not preserve the ledger.
-/

namespace MinervaOrder.CommunicationHistory.Configuration

variable {O I B Name : Type*} (C : Configuration O I B Name)

theorem selected_output_active {done : Finset B} {b : B} {o : O} {i : I}
    (selected : C.selected b = some (o, i)) :
    C.activeOutput done o ↔ born done (C.outputBirth o) ∧ b ∉ done := by
  constructor
  · intro h
    exact ⟨h.1, fun hb => C.consumed_output_inactive done hb selected h⟩
  · rintro ⟨birth, fresh⟩
    refine ⟨birth, ?_⟩
    intro c hc used
    cases hs : C.selected c with
    | none => simp [hs] at used
    | some pair =>
      obtain ⟨p, j⟩ := pair
      have hp : p = o := by simpa [hs] using used
      subst p
      exact fresh (C.output_once b c o i j selected hs ▸ hc)

theorem selected_input_active {done : Finset B} {b : B} {o : O} {i : I}
    (selected : C.selected b = some (o, i)) :
    C.activeInput done i ↔ born done (C.inputBirth i) ∧ b ∉ done := by
  constructor
  · intro h
    exact ⟨h.1, fun hb => C.consumed_input_inactive done hb selected h⟩
  · rintro ⟨birth, fresh⟩
    refine ⟨birth, ?_⟩
    intro c hc used
    cases hs : C.selected c with
    | none => simp [hs] at used
    | some pair =>
      obtain ⟨p, j⟩ := pair
      have hj : j = i := by simpa [hs] using used
      subst j
      exact fresh (C.input_once b c o p i selected hs ▸ hc)

theorem selected_pair_available {done : Finset B} {b : B} {o : O} {i : I}
    (selected : C.selected b = some (o, i)) :
    C.pairAvailable done o i ↔
      born done (C.outputBirth o) ∧ born done (C.inputBirth i) ∧ b ∉ done := by
  rw [pairAvailable, C.selected_output_active selected, C.selected_input_active selected]
  have complementary := C.complementary b o i selected
  tauto

variable [DecidableEq B]

def predecessors (b : B) : Finset B :=
  C.prerequisites b ∪ match C.selected b with
    | none => ∅
    | some (o, i) => (C.outputBirth o).toFinset ∪ (C.inputBirth i).toFinset

omit [DecidableEq B] in
private theorem born_iff_subset (done : Finset B) (birth : Option B) :
    born done birth ↔ birth.toFinset ⊆ done := by
  cases birth <;> simp [born]

theorem enabled_iff_predecessors (done : Finset B) (b : B) :
    C.Enabled done b ↔ b ∉ done ∧ C.predecessors b ⊆ done := by
  cases hs : C.selected b with
  | none => simp [Enabled, predecessors, hs]
  | some pair =>
    obtain ⟨o, i⟩ := pair
    simp only [Enabled, hs, C.selected_pair_available hs, predecessors,
      Finset.union_subset_iff, ← born_iff_subset]
    tauto

theorem enabled_mono {lower upper : Finset B} (included : lower ⊆ upper)
    {b : B} (enabled : C.Enabled lower b) (fresh : b ∉ upper) : C.Enabled upper b := by
  rw [C.enabled_iff_predecessors] at enabled ⊢
  exact ⟨fresh, enabled.2.trans included⟩

theorem enabled_diamond {done : Finset B} {b c : B}
    (hb : C.Enabled done b) (hc : C.Enabled done c) (distinct : b ≠ c) :
    C.Enabled (insert b done) c ∧ C.Enabled (insert c done) b ∧
      insert c (insert b done) = insert b (insert c done) := by
  refine ⟨C.enabled_mono (Finset.subset_insert _ _) hc ?_,
    C.enabled_mono (Finset.subset_insert _ _) hb ?_, Finset.insert_comm _ _ _⟩
  · simpa [Ne.symm distinct] using hc.1
  · simpa [distinct] using hb.1

/-- A predecessor outside the initial state must occur strictly earlier. -/
def OrderedFrom (done : Finset B) (word : List B) : Prop :=
  ∀ b ∈ word, ∀ a ∈ C.predecessors b, a ∈ done ∨ word.idxOf a < word.idxOf b

def PhysicalBefore : B → B → Prop :=
  Relation.TransGen fun a b => a ∈ C.predecessors b

private theorem orderedFrom_cons (done : Finset B) (b : B) (rest : List B)
    (fresh : b ∉ rest) :
    C.OrderedFrom done (b :: rest) ↔
      C.predecessors b ⊆ done ∧ C.OrderedFrom (insert b done) rest := by
  constructor
  · intro h
    constructor
    · intro a ha
      have earlier := h b List.mem_cons_self a ha
      simpa using earlier
    · intro c hc a ha
      have distinct : b ≠ c := fun eq => fresh (eq ▸ hc)
      rcases h c (List.mem_cons_of_mem b hc) a ha with hd | earlier
      · exact Or.inl (Finset.mem_insert_of_mem hd)
      · by_cases same : b = a
        · exact Or.inl (same ▸ Finset.mem_insert_self _ _)
        · exact Or.inr (by simpa [List.idxOf_cons_ne, same, distinct] using earlier)
  · rintro ⟨head, tail⟩ c hc a ha
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl (head ha)
    · have distinct : b ≠ c := fun eq => fresh (eq ▸ hc)
      rcases tail c hc a ha with hd | earlier
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Or.inr (by simp [List.idxOf_cons_ne, distinct])
        · exact Or.inl hd
      · by_cases same : b = a
        · subst a
          exact Or.inr (by simp [List.idxOf_cons_ne, distinct])
        · exact Or.inr (by simpa [List.idxOf_cons_ne, same, distinct] using earlier)

variable [DecidableEq O] [DecidableEq I] [DecidableEq Name] [Fintype O] [Fintype I]

theorem replay_isSome_iff (word : List B) (done : Finset B) (ledger : Ledger C) :
    (C.replay word (done, ledger)).isSome ↔
      word.Nodup ∧ (∀ b ∈ word, b ∉ done) ∧ C.OrderedFrom done word := by
  induction word generalizing done ledger with
  | nil => simp [replay, OrderedFrom]
  | cons b rest ih =>
    by_cases enabled : C.Enabled done b
    · rw [replay, if_pos enabled, ih]
      have head := (C.enabled_iff_predecessors done b).mp enabled
      constructor
      · rintro ⟨unique, fresh, order⟩
        have absent : b ∉ rest := fun hb => fresh b hb (Finset.mem_insert_self _ _)
        refine ⟨List.nodup_cons.mpr ⟨absent, unique⟩, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact head.1
          · exact fun hd => fresh c hc (Finset.mem_insert_of_mem hd)
        · exact (C.orderedFrom_cons done b rest absent).mpr ⟨head.2, order⟩
      · rintro ⟨unique, fresh, order⟩
        obtain ⟨absent, unique⟩ := List.nodup_cons.mp unique
        refine ⟨unique, ?_, ((C.orderedFrom_cons done b rest absent).mp order).2⟩
        intro c hc hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact absent hc
        · exact fresh c (List.mem_cons_of_mem b hc) hd
    · simp only [replay, if_neg enabled, Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨unique, fresh, order⟩
      apply enabled
      rw [C.enabled_iff_predecessors]
      exact ⟨fresh b List.mem_cons_self,
        ((C.orderedFrom_cons done b rest (List.nodup_cons.mp unique).1).mp order).1⟩

theorem complete_replay_iff (word : List B) (support : ∀ b, b ∈ word) :
    (C.replay word C.initial).isSome ↔
      word.Nodup ∧ ∀ a b, C.PhysicalBefore a b → word.idxOf a < word.idxOf b := by
  rw [initial, C.replay_isSome_iff]
  simp only [OrderedFrom, Finset.notMem_empty, not_false_eq_true, implies_true,
    true_and, false_or]
  constructor
  · rintro ⟨unique, order⟩
    refine ⟨unique, ?_⟩
    intro a b before
    induction before with
    | single h => exact order _ (support _) _ h
    | tail _ h ih => exact ih.trans (order _ (support _) _ h)
  · rintro ⟨unique, order⟩
    exact ⟨unique, fun b _ a h => order a b (.single h)⟩

theorem physicalBefore_irrefl (word : List B) (support : ∀ b, b ∈ word)
    (legal : (C.replay word C.initial).isSome) (b : B) : ¬C.PhysicalBefore b b := by
  intro loop
  exact Nat.lt_irrefl _ (((C.complete_replay_iff word support).mp legal).2 b b loop)

theorem complete_replay_iff_respects (acyclic : ∀ b, ¬C.PhysicalBefore b b)
    (word : List B) (support : ∀ b, b ∈ word) :
    (C.replay word C.initial).isSome ↔
      word.Nodup ∧ HistoryFibers.Respects (fun a b => a ∈ C.predecessors b) word := by
  rw [initial, C.replay_isSome_iff]
  simp only [OrderedFrom, Finset.notMem_empty, not_false_eq_true, implies_true,
    true_and, false_or]
  constructor
  · rintro ⟨unique, order⟩
    exact ⟨unique, fun a b h => (order b (support b) a h).le⟩
  · rintro ⟨unique, order⟩
    refine ⟨unique, ?_⟩
    intro b _ a h
    apply lt_of_le_of_ne (order a b h)
    intro eq
    have same : a = b := (List.idxOf_inj (support a)).mp eq
    exact acyclic b (.single (same ▸ h))

variable [Fintype B]

theorem complete_run_exists_iff :
    (∃ word : List B, (∀ b, b ∈ word) ∧ (C.replay word C.initial).isSome) ↔
      ∀ b, ¬C.PhysicalBefore b b := by
  constructor
  · rintro ⟨word, support, legal⟩
    exact C.physicalBefore_irrefl word support legal
  · intro acyclic
    have antisymmetric a b (ab : Relation.ReflTransGen (fun a b => a ∈ C.predecessors b) a b)
        (ba : Relation.ReflTransGen (fun a b => a ∈ C.predecessors b) b a) : a = b := by
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp ab with eq | ab
      · exact eq.symm
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp ba with eq | ba
      · exact eq
      · exact (acyclic a (ab.trans ba)).elim
    obtain ⟨word, unique, support, order⟩ :=
      HistoryFibers.exists_order_of_antisymmetric_closure _ antisymmetric
    exact ⟨word, support, (C.complete_replay_iff_respects acyclic word support).mpr
      ⟨unique, order⟩⟩

theorem complete_replay_iff_linearExtensions (acyclic : ∀ b, ¬C.PhysicalBefore b b)
    (word : List B) (support : ∀ b, b ∈ word) :
    (C.replay word C.initial).isSome ↔
      FiberConnectivity.Basic
        (CanonicalWords.linext (fun a b => a ∈ C.predecessors b) Finset.univ) word := by
  rw [C.complete_replay_iff_respects acyclic word support,
    HistoryFibers.basic_iff_respects _ word support]

theorem complete_orders_connected (left right : List B)
    (leftSupport : ∀ b, b ∈ left) (rightSupport : ∀ b, b ∈ right)
    (leftLegal : (C.replay left C.initial).isSome)
    (rightLegal : (C.replay right C.initial).isSome) :
    ∃ n, FiberConnectivity.Path
      (CanonicalWords.linext (fun a b => a ∈ C.predecessors b) Finset.univ) n left right ∧
      n ≤ left.length.choose 2 := by
  have acyclic := C.physicalBefore_irrefl left leftSupport leftLegal
  apply FiberConnectivity.connected _ right left
  · exact (C.complete_replay_iff_linearExtensions acyclic left leftSupport).mp leftLegal
  · exact (C.complete_replay_iff_linearExtensions acyclic right rightSupport).mp rightLegal
  · ext b
    simp [leftSupport, rightSupport]

theorem replay_of_physical_path {left right : List B} {n : ℕ}
    (support : ∀ b, b ∈ left) (legal : (C.replay left C.initial).isSome)
    (path : FiberConnectivity.Path
      (CanonicalWords.linext (fun a b => a ∈ C.predecessors b) Finset.univ) n left right) :
    (C.replay right C.initial).isSome := by
  have acyclic := C.physicalBefore_irrefl left support legal
  have rightSupport b := path.perm.mem_iff.mp (support b)
  exact (C.complete_replay_iff_linearExtensions acyclic right rightSupport).mpr
    (path.basic_right ((C.complete_replay_iff_linearExtensions acyclic left support).mp legal))

def PhysicalSwap (left right : List B) : Prop :=
  ∃ pre a b suffix ledger,
    left = pre ++ a :: b :: suffix ∧ right = pre ++ b :: a :: suffix ∧
    C.replay pre C.initial = some (pre.toFinset, ledger) ∧ a ≠ b ∧
    C.Enabled pre.toFinset a ∧ C.Enabled pre.toFinset b ∧
    C.Enabled (insert a pre.toFinset) b ∧ C.Enabled (insert b pre.toFinset) a ∧
    insert b (insert a pre.toFinset) = insert a (insert b pre.toFinset)

omit [Fintype B] in
theorem replay_swap_diamond {left right : List B} (swap : FiberConnectivity.AdjSwap left right)
    (leftLegal : (C.replay left C.initial).isSome) (rightLegal : (C.replay right C.initial).isSome) :
    C.PhysicalSwap left right := by
  obtain ⟨pre, a, b, suffix, rfl, rfl⟩ := swap
  rw [C.replay_append] at leftLegal rightLegal
  cases replayed : C.replay pre C.initial with
  | none => simp [replayed] at leftLegal
  | some state =>
    obtain ⟨done, ledger⟩ := state
    have done_eq : done = pre.toFinset := by
      simpa only [initial, Finset.empty_union] using C.replay_done replayed
    subst done
    simp only [replayed, Option.bind_some] at leftLegal rightLegal
    have first : C.Enabled pre.toFinset a := by
      by_contra absent
      simp [replay, absent] at leftLegal
    have second : C.Enabled pre.toFinset b := by
      by_contra absent
      simp [replay, absent] at rightLegal
    have after_first : C.Enabled (insert a pre.toFinset) b := by
      by_contra absent
      simp [replay, first, absent] at leftLegal
    have distinct : a ≠ b := by
      intro equal
      exact after_first.1 (equal ▸ Finset.mem_insert_self a pre.toFinset)
    exact ⟨pre, a, b, suffix, ledger, rfl, rfl, replayed, distinct, first, second,
      C.enabled_diamond first second distinct⟩

end MinervaOrder.CommunicationHistory.Configuration

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.selected_output_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.selected_output_active

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.selected_input_active' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.selected_input_active

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.selected_pair_available' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.selected_pair_available

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.enabled_iff_predecessors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.enabled_iff_predecessors

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.enabled_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.enabled_mono

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.enabled_diamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.enabled_diamond

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_isSome_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_isSome_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.physicalBefore_irrefl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.physicalBefore_irrefl

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff_respects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff_respects

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.complete_run_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.complete_run_exists_iff

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff_linearExtensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.complete_replay_iff_linearExtensions

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.complete_orders_connected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.complete_orders_connected

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_of_physical_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_of_physical_path

/-- info: 'MinervaOrder.CommunicationHistory.Configuration.replay_swap_diamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.Configuration.replay_swap_diamond
