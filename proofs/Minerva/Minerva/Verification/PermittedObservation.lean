import Minerva.Verification.DotMapObservationAdaptive

/-! Permission at a copy may depend on the entire sequence of deliveries
to that copy, newest first. The observer can still interleave copies and
choose both the next copy and its message from all previous answers. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display.Permission

open scoped Classical

variable {D I : Type}

abbrev Rule (D I : Type) := I → List (State D) → State D → Prop

/-- A local history is stored in reverse order. The proposed suffix is
in execution order. No message means no observation. -/
def Legal (A : Rule D I) (i : I) : List (State D) → List (State D) → Prop
  | _, [] => True
  | h, m :: ms => A i h m ∧ Legal A i (m :: h) ms

/-- Both continuations must respect the same rule. The rule sees the
deliveries, never the initial state or the replies. -/
def Permitted (A : Rule D I) : Plan D I → (I → List (State D)) → Prop
  | .done _, _ => True
  | .test i m yes no, h =>
      A i (h i) m ∧ Permitted A yes (Function.update h i (m :: h i)) ∧
        Permitted A no (Function.update h i (m :: h i))

/-- A frame denotes a cumulative cut, not necessarily an authorized raw
message. In particular the initial display is not free. -/
def Reachable (A : Rule D I) (q : State D) : Prop :=
  ∃ i ms, Legal A i [] ms ∧ q ∈ cuts empty ms

/-- Deliver a fixed list to one copy, then resume the same continuation
under every answer. -/
def deliver (i : I) : List (State D) → Plan D I → Plan D I
  | [], p => p
  | m :: ms, p => .test i m (deliver i ms p) (deliver i ms p)

theorem permit_deliver {A : Rule D I} {i : I} {ms : List (State D)}
    {h : I → List (State D)} {p : Plan D I} (ok : Legal A i (h i) ms)
    (tail : ∀ h', Permitted A p h') : Permitted A (deliver i ms p) h := by
  induction ms generalizing h with
  | nil => exact tail h
  | cons m ms ih =>
    obtain ⟨step, rest⟩ := ok
    have next := ih (h := Function.update h i (m :: h i))
      (by simpa only [Function.update_self] using rest)
    exact ⟨step, next, next⟩

/-- The continuation receives the changed copy. No other copy changes. -/
theorem run_deliver (i : I) (ms : List (State D)) (p : Plan D I) (c : I → State D) :
    ∃ c', (∀ j, j ≠ i → c' j = c j) ∧
      ((deliver i ms p).run c).1 = transcript (c i) ms ++ (p.run c').1 := by
  induction ms generalizing c with
  | nil => exact ⟨c, fun _ _ => rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨c', other, row⟩ := ih (Function.update c i (merge (c i) m))
    rw [Function.update_self] at row
    refine ⟨c', fun j ne => (other j ne).trans (Function.update_of_ne ne ..), ?_⟩
    by_cases present : Present (merge (c i) m) <;>
      simp [deliver, Plan.run, present, row, transcript]

private theorem lift_rows {A : Rule D I} {p : Plan D I} {h : I → List (State D)}
    {a b : I → State D} (valid : Permitted A p h)
    (same : ∀ i ms, Legal A i (h i) ms → transcript (a i) ms = transcript (b i) ms) :
    p.run a = p.run b := by
  induction p generalizing h a b with
  | done => rfl
  | test i m yes no hy hn =>
    obtain ⟨step, left, right⟩ := valid
    have first := same i [m] ⟨step, trivial⟩
    simp only [transcript, List.cons.injEq, decide_eq_decide, and_true] at first
    have next (j : I) (ms : List (State D))
        (ok : Legal A j (Function.update h i (m :: h i) j) ms) :
        transcript (Function.update a i (merge (a i) m) j) ms =
          transcript (Function.update b i (merge (b i) m) j) ms := by
      by_cases eq : j = i
      · subst j
        rw [Function.update_self] at ok
        rw [Function.update_self, Function.update_self]
        exact (List.cons.inj (same i (m :: ms) ⟨step, ok⟩)).2
      · rw [Function.update_of_ne eq] at ok
        rw [Function.update_of_ne eq, Function.update_of_ne eq]
        exact same j ms ok
    simp only [Plan.run, first, hy left next, hn right next]

/-- Equality on reachable cumulative cuts is exactly equality against
every adaptive interleaving, including the final guess and reply stream.
A distinguishing plan, when one exists, can be fixed and use one copy. -/
theorem indistinguishable_iff (A : Rule D I) (a b : State D) :
    (∀ p, Permitted A p (fun _ => []) →
      p.run (fun _ => a) = p.run (fun _ => b)) ↔
    ∀ q, Reachable A q → (Shows a q ↔ Shows b q) := by
  have row (s : State D) (ms : List (State D)) :
      transcript s ms = (cuts empty ms).map (bit s) := by
    simpa only [merge_empty] using transcript_eq s empty ms
  constructor
  · rintro same q ⟨i, ms, legal, mem⟩
    let p : Plan D I := .done empty
    obtain ⟨_, _, ha⟩ := run_deliver i ms p (fun _ => a)
    obtain ⟨_, _, hb⟩ := run_deliver i ms p (fun _ => b)
    have eq := congrArg Prod.fst
      (same (deliver i ms p) (permit_deliver legal (fun _ => trivial)))
    simp only [ha, hb, p, Plan.run, List.append_nil, row, List.map_eq_map_iff] at eq
    exact decide_eq_decide.mp (eq q mem)
  · intro same p valid
    apply lift_rows valid
    intro i ms legal
    rw [row, row, List.map_eq_map_iff]
    exact fun q mem => decide_eq_decide.mpr (same q ⟨i, ms, legal, mem⟩)

/-- Related starting states must agree on the whole adaptive outcome.
The relation can specify a restricted domain and need not be transitive. -/
def Safe (A : Rule D I) (R : State D → State D → Prop) : Prop :=
  ∀ a b, R a b → ∀ p, Permitted A p (fun _ => []) →
    p.run (fun _ => a) = p.run (fun _ => b)

/-- Inclusion of admitted histories. Rules can disagree off their
reachable histories without changing the language. -/
def Refines (A B : Rule D I) : Prop :=
  ∀ i ms, Legal A i [] ms → Legal B i [] ms

def Harmless (R : State D → State D → Prop) (q : State D) : Prop :=
  ∀ a b, R a b → (Shows a q ↔ Shows b q)

/-- Check the cumulative cut including the proposed delivery. This uses
only the rule, the protected pairs and the public delivery history. -/
def monitor (A : Rule D I) (R : State D → State D → Prop) : Rule D I :=
  fun i h m => A i h m ∧ Harmless R ((m :: h).reverse.foldl merge empty)

private theorem monitor_iff (A : Rule D I) (R : State D → State D → Prop) (i : I)
    (h ms : List (State D)) :
    Legal (monitor A R) i h ms ↔
      Legal A i h ms ∧ ∀ q ∈ cuts (h.reverse.foldl merge empty) ms, Harmless R q := by
  induction ms generalizing h with
  | nil => simp [Legal, cuts]
  | cons m ms ih =>
    simp only [Legal, monitor, ih, cuts, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.forall_mem_cons]
    exact ⟨fun ⟨⟨step, safe⟩, valid, later⟩ => ⟨⟨step, valid⟩, safe, later⟩,
      fun ⟨⟨step, valid⟩, safe, later⟩ => ⟨⟨step, safe⟩, valid, later⟩⟩

/-- The monitor admits the greatest safe sublanguage, including when
the base policy already imposes history-dependent restrictions. -/
theorem greatest (A B : Rule D I) (R : State D → State D → Prop) :
    Refines B (monitor A R) ↔ Refines B A ∧ Safe B R := by
  constructor
  · intro sub
    refine ⟨fun i ms ok => ((monitor_iff ..).mp (sub i ms ok)).1, ?_⟩
    intro a b pair
    apply (indistinguishable_iff ..).mpr
    rintro q ⟨i, ms, legal, cut⟩
    exact ((monitor_iff ..).mp (sub i ms legal)).2 q cut a b pair
  · rintro ⟨sub, safe⟩ i ms ok
    apply (monitor_iff ..).mpr
    exact ⟨sub i ms ok, fun q cut a b pair =>
      (indistinguishable_iff ..).mp (safe a b pair) q ⟨i, ms, ok, cut⟩⟩

theorem monitor_safe (A : Rule D I) (R : State D → State D → Prop) :
    Refines (monitor A R) A ∧ Safe (monitor A R) R :=
  (greatest ..).mp (fun _ _ ok => ok)

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.permit_deliver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.permit_deliver

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.run_deliver' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.run_deliver

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.indistinguishable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.indistinguishable_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.greatest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.greatest

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.monitor_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.monitor_safe
