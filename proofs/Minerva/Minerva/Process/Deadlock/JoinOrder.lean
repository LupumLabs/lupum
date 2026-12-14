import Minerva.Process.Deadlock.Join

/-!
# A resource order for mutex and one-use join scripts

Mutex names and thread completions share a strict order. Each acquire or join
is above the requesting thread's completion and every mutex held at that prefix.
Releases and finished scripts request no resource. The resulting certificate
concerns the closed script model, independently of native resource storage.
-/

namespace Minerva.Process.Deadlock.Join.Order

open MinervaOrder.Spine

variable {L Θ : Type*}

/-- The resource requested by an operation; releasing is not a request. -/
def request : Op L Θ → Option (L ⊕ Θ)
  | .acquire l => some (.inl l)
  | .release _ => none
  | .join j => some (.inr j)

/-- Only an acquire or join at the current head names a requested resource. -/
def requested (s : State L Θ) (i : Θ) : Option (L ⊕ Θ) :=
  (s.program i).head?.bind request

/-- Every wait has a requested resource, without choosing one for finished threads. -/
theorem waitsFor_has_request {s : State L Θ} {i j : Θ} (h : WaitsFor s i j) :
    ∃ r, requested s i = some r := by
  rcases h with ⟨l, rest, hp, -⟩ | ⟨rest, hp, -⟩
  · exact ⟨.inl l, by simp [requested, hp, request]⟩
  · exact ⟨.inr j, by simp [requested, hp, request]⟩

private theorem requested_head {s : State L Θ} {i : Θ} {r : L ⊕ Θ}
    (h : requested s i = some r) :
    ∃ op rest, s.program i = op :: rest ∧ request op = some r := by
  cases hp : s.program i with
  | nil => simp [requested, hp] at h
  | cons op rest => exact ⟨op, rest, rfl, by simpa [requested, hp] using h⟩

section Static

variable [DecidableEq L]

/-- A request lies above its owner's completion and every held mutex. -/
def requestOk (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop) (i : Θ) (H : Finset L)
    (op : Op L Θ) : Prop :=
  match request op with
  | none => True
  | some r => lt (.inr i) r ∧ ∀ l ∈ H, lt (.inl l) r

/-- The resource-order condition at every syntactic prefix of every script. -/
def ResourceOrdered (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop)
    (P : Θ → List (Op L Θ)) : Prop :=
  ∀ i u op v, P i = u ++ op :: v → requestOk lt i (held u) op

instance instDecidableRequestOk (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop) [DecidableRel lt]
    (i : Θ) (H : Finset L) (op : Op L Θ) : Decidable (requestOk lt i H op) := by
  cases op <;> unfold requestOk request <;> infer_instance

/-- The prefix law is the existing deterministic check along each script. -/
theorem resourceOrdered_iff (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop)
    (P : Θ → List (Op L Θ)) :
    ResourceOrdered lt P ↔ ∀ i, Along (requestOk lt i) ∅ (P i) := by
  simp only [ResourceOrdered, along_iff, held]

instance instDecidableResourceOrdered [Fintype Θ]
    (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop) [DecidableRel lt]
    (P : Θ → List (Op L Θ)) : Decidable (ResourceOrdered lt P) :=
  decidable_of_iff (∀ i, Along (requestOk lt i) ∅ (P i)) (resourceOrdered_iff lt P).symm

/-- At a requesting head, executed-prefix tracking turns the law into owner bounds. -/
theorem tracks_request_bounds {lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop}
    {P : Θ → List (Op L Θ)} (ord : ResourceOrdered lt P) {s : State L Θ}
    (hs : Tracks P s) {i : Θ} {r : L ⊕ Θ} (hi : requested s i = some r) :
    lt (.inr i) r ∧ ∀ l, s.holder l = some i → lt (.inl l) r := by
  obtain ⟨op, rest, hp, hr⟩ := requested_head hi
  obtain ⟨u, hP, hH⟩ := hs.program i
  have ho := ord i u op rest (hp ▸ hP)
  rw [requestOk, hr] at ho
  exact ⟨ho.1, fun l hl => ho.2 l ((hH l).mp hl)⟩

/-- Along mixed wait paths, the requested resources strictly increase. -/
theorem tracks_lt_of_waitsFor {lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop}
    [IsTrans (L ⊕ Θ) lt] {P : Θ → List (Op L Θ)} (ord : ResourceOrdered lt P)
    {s : State L Θ} (hs : Tracks P s) {x y : Θ}
    (hxy : Relation.TransGen (WaitsFor s) x y) {rx ry : L ⊕ Θ}
    (hx : requested s x = some rx) (hy : requested s y = some ry) : lt rx ry := by
  have edge : ∀ {x y rx ry}, WaitsFor s x y → requested s x = some rx →
      requested s y = some ry → lt rx ry := by
    intro x y rx ry hxy hx hy
    obtain ⟨hown, hheld⟩ := tracks_request_bounds ord hs hy
    rcases hxy with ⟨l, rest, hp, hl⟩ | ⟨rest, hp, -⟩
    · have hr : Sum.inl l = rx := Option.some.inj (by simpa [requested, hp, request] using hx)
      exact hr ▸ hheld l hl
    · have hr : Sum.inr y = rx := Option.some.inj (by simpa [requested, hp, request] using hx)
      exact hr ▸ hown
  induction hxy generalizing ry with
  | single hxy => exact edge hxy hx hy
  | tail _ hmy ih =>
    obtain ⟨rm, hm⟩ := waitsFor_has_request hmy
    exact _root_.trans (ih hm) (edge hmy hm hy)

/-- Order and prefix tracking alone exclude a mixed wait cycle. -/
theorem tracks_no_waitCycle {lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop}
    [IsStrictOrder (L ⊕ Θ) lt] {P : Θ → List (Op L Θ)} (ord : ResourceOrdered lt P)
    {s : State L Θ} (hs : Tracks P s) : ¬WaitCycle s := by
  rintro ⟨j, hj⟩
  obtain ⟨z, hjz, -⟩ := Relation.TransGen.head'_iff.mp hj
  obtain ⟨r, hr⟩ := waitsFor_has_request hjz
  exact irrefl_of lt r (tracks_lt_of_waitsFor ord hs hj hr hr)

end Static

section Rule

variable [DecidableEq L] [DecidableEq Θ]

/-- The mixed order law uses existing validity assumptions to exclude terminal blockage. -/
theorem deadlockFree_of_resourceOrdered [Fintype Θ]
    (lt : (L ⊕ Θ) → (L ⊕ Θ) → Prop) [IsStrictOrder (L ⊕ Θ) lt]
    {P : Θ → List (Op L Θ)} (wf : WF P) (bal : Balanced P) (lin : JoinLinear P)
    (ord : ResourceOrdered lt P) : DeadlockFree system Final (root P) :=
  (deadlockFree_iff_no_waitCycle wf bal lin).mpr fun _ hs =>
    tracks_no_waitCycle ord (tracks_of_reach hs)

end Rule

end Minerva.Process.Deadlock.Join.Order

/-- info: 'Minerva.Process.Deadlock.Join.Order.waitsFor_has_request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.waitsFor_has_request

/-- info: 'Minerva.Process.Deadlock.Join.Order.instDecidableRequestOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.instDecidableRequestOk

/-- info: 'Minerva.Process.Deadlock.Join.Order.resourceOrdered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.resourceOrdered_iff

/-- info: 'Minerva.Process.Deadlock.Join.Order.instDecidableResourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.instDecidableResourceOrdered

/-- info: 'Minerva.Process.Deadlock.Join.Order.tracks_request_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.tracks_request_bounds

/-- info: 'Minerva.Process.Deadlock.Join.Order.tracks_lt_of_waitsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.tracks_lt_of_waitsFor

/-- info: 'Minerva.Process.Deadlock.Join.Order.tracks_no_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.tracks_no_waitCycle

/-- info: 'Minerva.Process.Deadlock.Join.Order.deadlockFree_of_resourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.deadlockFree_of_resourceOrdered
