import MinervaOrder.SpineOutcomes

/-!
# Observation-safe pruning

Monitors lift strict executions to the existing spine. A persistent choice
covers every prefix before the selected label, including temporarily disabled
competitors. Pruning preserves complete outcomes; it does not preserve budgeted
prefixes, attempted selections, or elapsed time.
-/

namespace MinervaOrder.Spine

variable {S A Q O : Type*}

namespace LTS

/-- The update observes the actual source, label, and target of a strict edge. -/
def withMonitor (T : LTS S A) (update : Q → S → A → S → Q) : LTS (S × Q) A :=
  ⟨fun s a t => T.step s.1 a t.1 ∧ t.2 = update s.2 s.1 a t.1⟩

theorem withMonitor_bisimulation (T : LTS S A) (update : Q → S → A → S → Q) :
    Bisimulation (T.withMonitor update) T (fun q s => q.1 = s) := by
  constructor
  · rintro q s rfl a r hs
    exact ⟨r.1, hs.1, rfl⟩
  · rintro s q rfl a t hs
    exact ⟨(t, update q.2 q.1 a t), ⟨hs, rfl⟩, rfl⟩

theorem withMonitor_sat_iff (T : LTS S A) (update : Q → S → A → S → Q)
    (q : S × Q) (φ : Formula A) : Sat (T.withMonitor update) q φ ↔ Sat T q.1 φ :=
  (T.withMonitor_bisimulation update).sat_iff rfl φ

theorem withMonitor_terminal_iff (T : LTS S A) (update : Q → S → A → S → Q)
    (s : S × Q) : (T.withMonitor update).Terminal s ↔ T.Terminal s.1 := by
  constructor
  · intro ht a t hstep
    exact ht a (t, update s.2 s.1 a t) ⟨hstep, rfl⟩
  · intro ht a t hstep
    exact ht a t.1 hstep.1

theorem withMonitor_path_project {T : LTS S A} {update : Q → S → A → S → Q}
    {w : List A} {s t : S × Q} (h : (T.withMonitor update).Path w s t) :
    T.Path w s.1 t.1 := by
  induction h with
  | nil s => exact Path.nil _
  | cons hs _ ih => exact Path.cons hs.1 ih

theorem withMonitor_path_lift {T : LTS S A} (update : Q → S → A → S → Q)
    {w : List A} {s t : S} (h : T.Path w s t) (q : Q) :
    ∃ r, (T.withMonitor update).Path w (s, q) (t, r) := by
  induction h generalizing q with
  | nil s => exact ⟨q, Path.nil _⟩
  | cons hs _ ih =>
    obtain ⟨r, hr⟩ := ih (update q _ _ _)
    exact ⟨r, Path.cons ⟨hs, rfl⟩ hr⟩

/-- Four actual edges and equal accumulated updates license this one swap. -/
theorem withMonitor_square {T : LTS S A} {update : Q → S → A → S → Q}
    {s sa sb t : S} {a b : A} (ha : T.step s a sa) (hb : T.step s b sb)
    (hab : T.step sa b t) (hba : T.step sb a t) (q : Q)
    (hupdate : update (update q s a sa) sa b t = update (update q s b sb) sb a t) :
    (T.withMonitor update).Path [a, b] (s, q)
      (t, update (update q s a sa) sa b t) ∧
    (T.withMonitor update).Path [b, a] (s, q)
      (t, update (update q s a sa) sa b t) := by
  exact ⟨Path.cons (q := (sa, update q s a sa)) ⟨ha, rfl⟩
      (Path.cons ⟨hab, rfl⟩ (Path.nil _)),
    Path.cons (q := (sb, update q s b sb)) ⟨hb, rfl⟩
      (Path.cons ⟨hba, hupdate⟩ (Path.nil _))⟩

/-- The retained relation always checks the original strict edge. -/
def prune (T : LTS S A) (keep : S → A → Prop) : LTS S A :=
  ⟨fun s a t => T.step s a t ∧ keep s a⟩

theorem prune_path_project {T : LTS S A} {keep : S → A → Prop}
    {w : List A} {s t : S} (h : (T.prune keep).Path w s t) : T.Path w s t := by
  induction h with
  | nil s => exact Path.nil _
  | cons hs _ ih => exact Path.cons hs.1 ih

/-- A forced strict step may summarize analysis, while its intermediate state stays real. -/
theorem outcomes_eq_of_forced_step {T : LTS S A} {s t : S} {a : A}
    (hstep : T.step s a t) (unique : ∀ b u, T.step s b u → u = t)
    (observe : S → O) : T.outcomes observe s = T.outcomes observe t := by
  apply Set.Subset.antisymm
  · rintro o ⟨z, hsz, hz, ho⟩
    obtain ⟨w, hw⟩ := (reach_iff_path _).mp hsz
    cases hw with
    | nil => exact False.elim (hz a t hstep)
    | cons hs ht =>
      obtain rfl := unique _ _ hs
      exact ⟨z, ht.reach, hz, ho⟩
  · exact outcomes_shrink (Reach.single hstep)

end LTS

/-- Applied to a monitored spine, the join includes the accumulated observation. -/
structure PersistentChoice (T : LTS S A) (entry : S) (selected : A) where
  region : Set S
  contains_entry : entry ∈ region
  closed : ∀ s ∈ region, ∀ b t, b ≠ selected → T.step s b t → t ∈ region
  enabled : ∀ s ∈ region, ∃ t, T.step s selected t
  commute : ∀ s ∈ region, ∀ b t u, b ≠ selected → T.step s b t →
    T.step t selected u → ∃ v, T.step s selected v ∧ T.step v b u

namespace PersistentChoice

variable {T : LTS S A} {s : S} {a : A}

/-- Every completion has a representative starting with the selected action. -/
theorem first (C : PersistentChoice T s a) {w : List A} {z : S}
    (hw : T.Path w s z) (hz : T.Terminal z) :
    ∃ t v, T.step s a t ∧ T.Path v t z := by
  have move : ∀ {w : List A} {x z : S}, T.Path w x z → x ∈ C.region →
      T.Terminal z → ∃ t v, T.step x a t ∧ T.Path v t z := by
    intro w x z hpath
    induction hpath with
    | nil x =>
      intro hx ht
      obtain ⟨t, hstep⟩ := C.enabled x hx
      exact False.elim (ht a t hstep)
    | @cons b x y z w hxy _ ih =>
      intro hx ht
      by_cases hb : b = a
      · subst b
        exact ⟨y, w, hxy, ‹T.Path w y z›⟩
      · obtain ⟨u, v, hyu, huz⟩ := ih (C.closed x hx b y hb hxy) ht
        obtain ⟨t, hxt, htu⟩ := C.commute x hx b y u hb hxy hyu
        exact ⟨t, b :: v, hxt, LTS.Path.cons htu huz⟩
  exact move hw C.contains_entry hz

end PersistentChoice

/-- At each source retain every edge, or retain a certified persistent label. -/
structure Pruning (T : LTS S A) (keep : S → A → Prop) : Prop where
  choice : ∀ s, (∀ a t, T.step s a t → keep s a) ∨
    ∃ a, keep s a ∧ Nonempty (PersistentChoice T s a)

namespace Pruning

variable {T : LTS S A} {keep : S → A → Prop}

theorem terminal_iff (C : Pruning T keep) (s : S) :
    (T.prune keep).Terminal s ↔ T.Terminal s := by
  constructor
  · intro ht a t hstep
    rcases C.choice s with hall | ⟨b, hb, ⟨P⟩⟩
    · exact ht a t ⟨hstep, hall a t hstep⟩
    · obtain ⟨u, hu⟩ := P.enabled s P.contains_entry
      exact ht b u ⟨hu, hb⟩
  · intro ht a t hstep
    exact ht a t hstep.1

/-- Rank belongs to strict execution, independently of any blocker ranking. -/
theorem complete_path (C : Pruning T keep) (rank : S → ℕ)
    (decreases : ∀ s a t, T.step s a t → rank t < rank s)
    {s z : S} {w : List A} (hw : T.Path w s z) (hz : T.Terminal z) :
    ∃ v, (T.prune keep).Path v s z := by
  have go : ∀ n s, rank s = n → ∀ {w z}, T.Path w s z → T.Terminal z →
      ∃ v, (T.prune keep).Path v s z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hn w z hw hz
      cases hw with
      | nil => exact ⟨[], LTS.Path.nil _⟩
      | @cons a s t z w hst htz =>
        rcases C.choice s with hall | ⟨b, hb, ⟨P⟩⟩
        · obtain ⟨v, hv⟩ := ih (rank t) (hn ▸ decreases s a t hst) t rfl htz hz
          exact ⟨a :: v, LTS.Path.cons ⟨hst, hall a t hst⟩ hv⟩
        · obtain ⟨u, v, hsu, huz⟩ := P.first (LTS.Path.cons hst htz) hz
          obtain ⟨v', hv'⟩ := ih (rank u) (hn ▸ decreases s b u hsu) u rfl huz hz
          exact ⟨b :: v', LTS.Path.cons ⟨hsu, hb⟩ hv'⟩
  exact go (rank s) s rfl hw hz

/-- Both inclusions preserve every may/must predicate on the declared readout. -/
theorem outcomes_eq (C : Pruning T keep) (rank : S → ℕ)
    (decreases : ∀ s a t, T.step s a t → rank t < rank s)
    (observe : S → O) (s : S) :
    (T.prune keep).outcomes observe s = T.outcomes observe s := by
  ext o
  constructor
  · rintro ⟨z, hsz, hz, ho⟩
    obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp hsz
    exact ⟨z, (LTS.prune_path_project hw).reach, (C.terminal_iff z).mp hz, ho⟩
  · rintro ⟨z, hsz, hz, ho⟩
    obtain ⟨w, hw⟩ := (LTS.reach_iff_path _).mp hsz
    obtain ⟨v, hv⟩ := C.complete_path rank decreases hw hz
    exact ⟨z, hv.reach, (C.terminal_iff z).mpr hz, ho⟩

end Pruning
end MinervaOrder.Spine

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_terminal_iff

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_path_project' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_path_project

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_path_lift' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_path_lift

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_square' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_square

/-- info: 'MinervaOrder.Spine.LTS.prune_path_project' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.prune_path_project

/-- info: 'MinervaOrder.Spine.LTS.outcomes_eq_of_forced_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.outcomes_eq_of_forced_step

/-- info: 'MinervaOrder.Spine.PersistentChoice.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.PersistentChoice.first

/-- info: 'MinervaOrder.Spine.Pruning.terminal_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Pruning.terminal_iff

/-- info: 'MinervaOrder.Spine.Pruning.complete_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Pruning.complete_path

/-- info: 'MinervaOrder.Spine.Pruning.outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Pruning.outcomes_eq

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_bisimulation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_bisimulation

/-- info: 'MinervaOrder.Spine.LTS.withMonitor_sat_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.LTS.withMonitor_sat_iff
