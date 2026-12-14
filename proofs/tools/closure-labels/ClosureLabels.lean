/-!
# Closure labels

Labellings checked edge by edge against reachability rules, on core Lean 4.31 with
no imports. Rules are sets of modules after selectors are resolved. The README's table lists
each statement with its theorem; `MerciClosure` and `MerciSeal` are definitions in this file
modelling an unlanded merci draft described there by hash.
-/

namespace ClosureLabels

universe u
variable {α : Type u}

/-! ## Walks -/

/-- Reflexive-transitive reach along `E`, leaving a module only when `expand` holds. -/
inductive Walk (E : α → α → Prop) (expand : α → Prop) : α → α → Prop
  | refl (a : α) : Walk E expand a a
  | step {a b c : α} : expand a → E a b → Walk E expand b c → Walk E expand a c

/-- `I` is closed under the imports of the modules it expands. -/
def Closed (E : α → α → Prop) (expand : α → Prop) (I : α → Prop) : Prop :=
  ∀ a b, I a → expand a → E a b → I b

theorem walk_closed {E : α → α → Prop} {expand I : α → Prop} (hI : Closed E expand I) :
    ∀ {a b}, Walk E expand a b → I a → I b := by
  intro a b h
  induction h with
  | refl => exact id
  | step he hab _ ih => exact fun ha => ih (hI _ _ ha he hab)

theorem walk_snoc {E : α → α → Prop} {expand : α → Prop} :
    ∀ {a b c}, Walk E expand a b → expand b → E b c → Walk E expand a c := by
  intro a b c h
  induction h with
  | refl a => exact fun he hbc => Walk.step he hbc (Walk.refl _)
  | step he hab _ ih => exact fun he' hbc => Walk.step he hab (ih he' hbc)

theorem Walk.mono {E E' : α → α → Prop} {ex ex' : α → Prop}
    (hE : ∀ a b, E a b → E' a b) (hx : ∀ a, ex a → ex' a) :
    ∀ {a b}, Walk E ex a b → Walk E' ex' a b := by
  intro a b h
  induction h with
  | refl => exact Walk.refl _
  | step he hab _ ih => exact Walk.step (hx _ he) (hE _ _ hab) ih

theorem Walk.trans {E : α → α → Prop} {ex : α → Prop} :
    ∀ {a b c}, Walk E ex a b → Walk E ex b c → Walk E ex a c := by
  intro a b c h1 h2
  induction h1 with
  | refl => exact h2
  | step he hab _ ih => exact Walk.step he hab (ih h2)

/-- A walk from a module that does not expand ends there. -/
theorem walk_stuck {E : α → α → Prop} {ex : α → Prop} {a b : α} (h : ¬ ex a)
    (hw : Walk E ex a b) : b = a := by
  cases hw with
  | refl => rfl
  | step he _ _ => exact absurd he h

/-- `E` with the import `a → b` added. -/
abbrev AddEdge (E : α → α → Prop) (a b : α) : α → α → Prop :=
  fun u v => E u v ∨ (u = a ∧ v = b)

/-! ## The intake theorems -/

/-- T2: a family of rules `(R i, X i, expand i)` holds iff some labelling `t` (one bit per
rule) seeds the roots, avoids the forbidden modules, and holds across every edge out of an
expanded module. -/
theorem closure_iff_labelling (E : α → α → Prop) {ι : Type u}
    (R X expand : ι → α → Prop) :
    (∀ i r x, R i r → X i x → ¬ Walk E (expand i) r x) ↔
    ∃ t : α → ι → Prop,
      (∀ i r, R i r → t r i) ∧ (∀ i x, t x i → ¬ X i x) ∧
      (∀ i a b, t a i → expand i a → E a b → t b i) := by
  constructor
  · intro h
    refine ⟨fun v i => ∃ r, R i r ∧ Walk E (expand i) r v, ?_, ?_, ?_⟩
    · intro i r hr; exact ⟨r, hr, Walk.refl r⟩
    · intro i x ⟨r, hr, hw⟩ hx; exact h i r x hr hx hw
    · intro i a b ⟨r, hr, hw⟩ he hab; exact ⟨r, hr, walk_snoc hw he hab⟩
  · intro ⟨t, hR, hX, hE⟩ i r x hr hx hw
    exact hX i x (walk_closed (I := fun v => t v i) (fun a b => hE i a b) hw (hR i r hr)) hx

/-- One rule, the certificate direction of `closure_iff_labelling`. -/
theorem safe_of_labelling {E : α → α → Prop} {ex R X : α → Prop} (t : α → Prop)
    (hR : ∀ r, R r → t r) (hX : ∀ x, t x → ¬ X x) (hE : ∀ a b, t a → ex a → E a b → t b) :
    ∀ r x, R r → X x → ¬ Walk E ex r x :=
  (closure_iff_labelling E (ι := PUnit) (fun _ => R) (fun _ => X) (fun _ => ex)).mpr
    ⟨fun v _ => t v, fun _ => hR, fun _ => hX, fun _ => hE⟩ ⟨⟩

/-- T1 with its load-time obligation: an edge-respecting labelling into a small structure
`ok` proves a no-path rule once the structure itself shows no root label reaches a
forbidden label. -/
theorem labelling_sound {L : Type u} (E : α → α → Prop) (lab : α → L) (ok : L → L → Prop)
    (R X : α → Prop) (respect : ∀ a b, E a b → ok (lab a) (lab b))
    (obligation : ∀ r x, R r → X x → ¬ Walk ok (fun _ => True) (lab r) (lab x)) :
    ∀ r x, R r → X x → ¬ Walk E (fun _ => True) r x := by
  intro r x hr hx hw
  apply obligation r x hr hx
  clear hr hx obligation
  induction hw with
  | refl => exact Walk.refl _
  | step _ hab _ ih => exact Walk.step trivial (respect _ _ hab) ih

/-- C1, weak form: a labelling respected by every edge proves a no-path rule, with no seeds
and no load-time obligation. -/
def RespectAlone : Prop :=
  ∀ (β L : Type) (E : β → β → Prop) (lab : β → L) (ok : L → L → Prop) (R X : β → Prop),
    (∀ a b, E a b → ok (lab a) (lab b)) → ∀ r x, R r → X x → ¬ Walk E (fun _ => True) r x

/-- C1 refuted: one edge `true → false`, the identity labelling, that edge as structure. -/
theorem respect_alone_fails : ¬ RespectAlone := fun h =>
  h Bool Bool (fun a b => a = true ∧ b = false) id (fun a b => a = true ∧ b = false)
    (· = true) (· = false) (fun _ _ hab => hab) true false rfl rfl
    (Walk.step trivial ⟨rfl, rfl⟩ (Walk.refl _))

/-- On a safe graph, adding `a → b` creates a forbidden walk iff `a` is reached and
expanded and `b` reaches a forbidden module. -/
theorem add_edge (E : α → α → Prop) (expand R X : α → Prop) (a b : α)
    (safe : ∀ r x, R r → X x → ¬ Walk E expand r x) :
    (∃ r x, R r ∧ X x ∧ Walk (AddEdge E a b) expand r x) ↔
    ((∃ r, R r ∧ Walk E expand r a) ∧ expand a ∧ ∃ x, X x ∧ Walk E expand b x) := by
  constructor
  · intro ⟨r, x, hr, hx, hw⟩
    -- a walk in `E + (a, b)` stays in `E` or splits at its first use of the new edge
    have key : ∀ {u v}, Walk (AddEdge E a b) expand u v →
        Walk E expand u v ∨ (Walk E expand u a ∧ expand a ∧ Walk (AddEdge E a b) expand b v) := by
      intro u v h
      induction h with
      | refl => exact Or.inl (Walk.refl _)
      | @step p q w he hpq hw' ih =>
        cases hpq with
        | inl hE =>
          cases ih with
          | inl h1 => exact Or.inl (Walk.step he hE h1)
          | inr h2 => exact Or.inr ⟨Walk.step he hE h2.1, h2.2.1, h2.2.2⟩
        | inr hab =>
          obtain ⟨rfl, rfl⟩ := hab
          exact Or.inr ⟨Walk.refl _, he, hw'⟩
    -- the suffix after the first use: cut again at its last use
    have tail : ∀ {u v}, Walk (AddEdge E a b) expand u v →
        Walk E expand u v ∨ Walk E expand b v := by
      intro u v h
      induction h with
      | refl => exact Or.inl (Walk.refl _)
      | @step p q w he hpq hw' ih =>
        cases ih with
        | inr h2 => exact Or.inr h2
        | inl h1 =>
          cases hpq with
          | inl hE => exact Or.inl (Walk.step he hE h1)
          | inr hab => obtain ⟨rfl, rfl⟩ := hab; exact Or.inr h1
    cases key hw with
    | inl h1 => exact absurd h1 (safe r x hr hx)
    | inr h2 =>
      refine ⟨⟨r, hr, h2.1⟩, h2.2.1, x, hx, ?_⟩
      cases tail h2.2.2 with
      | inl h => exact h
      | inr h => exact h
  · intro ⟨⟨r, hr, hra⟩, he, x, hx, hbx⟩
    have lift : ∀ {u v}, Walk E expand u v → Walk (AddEdge E a b) expand u v :=
      Walk.mono (fun _ _ => Or.inl) (fun _ => id)
    exact ⟨r, x, hr, hx, Walk.trans (walk_snoc (lift hra) he (Or.inr ⟨rfl, rfl⟩)) (lift hbx)⟩

/-- T3 on three modules: no edge relation `A` accepts exactly the graphs in which `0` does
not reach `2`. -/
theorem no_fixed_envelope :
    ¬ ∃ A : Fin 3 → Fin 3 → Prop, ∀ E : Fin 3 → Fin 3 → Prop,
      (∀ u v, E u v → A u v) ↔ ¬ Walk E (fun _ => True) 0 2 := by
  intro ⟨A, hA⟩
  let E1 : Fin 3 → Fin 3 → Prop := fun u v => u = 0 ∧ v = 1
  let E2 : Fin 3 → Fin 3 → Prop := fun u v => u = 1 ∧ v = 2
  let E3 : Fin 3 → Fin 3 → Prop := fun u v => E1 u v ∨ E2 u v
  have s1 : ¬ Walk E1 (fun _ => True) 0 2 := by
    intro h
    cases h with
    | step _ h01 h12 =>
      obtain ⟨_, rfl⟩ := h01
      cases h12 with
      | step _ h1x _ => exact absurd h1x.1 (by decide +kernel)
  have s2 : ¬ Walk E2 (fun _ => True) 0 2 := by
    intro h
    cases h with
    | step _ h0x _ => exact absurd h0x.1 (by decide +kernel)
  have a01 : A 0 1 := ((hA E1).mpr s1) 0 1 ⟨rfl, rfl⟩
  have a12 : A 1 2 := ((hA E2).mpr s2) 1 2 ⟨rfl, rfl⟩
  have sub : ∀ u v, E3 u v → A u v := by
    intro u v h
    cases h with
    | inl h => obtain ⟨rfl, rfl⟩ := h; exact a01
    | inr h => obtain ⟨rfl, rfl⟩ := h; exact a12
  exact (hA E3).mp sub
    (Walk.step trivial (Or.inl ⟨rfl, rfl⟩) (Walk.step trivial (Or.inr ⟨rfl, rfl⟩) (Walk.refl _)))

/-! ## C2: the new pair alone -/

/-- C2, weak form: whether adding `a → b` to a safe graph breaks a rule is decided by a test
that sees the pair and the rule, not the rest of the graph. -/
def PairAlone (β : Type) (R X : β → Prop) : Prop :=
  ∃ P : β → β → Prop, ∀ E : β → β → Prop, (∀ r x, R r → X x → ¬ Walk E (fun _ => True) r x) →
    ∀ a b, (∃ r x, R r ∧ X x ∧ Walk (AddEdge E a b) (fun _ => True) r x) ↔ P a b

/-- `r → a` and `b → x`, as `0 → 1` and `2 → 3`. -/
abbrev pairGraph : Fin 4 → Fin 4 → Prop := fun u v => (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3)

/-- C2 refuted: root `0`, forbidden `3`, `a = 1` and `b = 2` both permitted. Adding `1 → 2`
breaks `pairGraph` and not the empty graph, so for this rule on `Fin 4` no test of the pair
alone decides additions to safe graphs. -/
theorem pair_alone_fails : ¬ PairAlone (Fin 4) (· = 0) (· = 3) := by
  intro ⟨P, hP⟩
  have s₀ : ∀ r x, r = (0 : Fin 4) → x = 3 → ¬ Walk (fun _ _ => False) (fun _ => True) r x :=
    safe_of_labelling (R := (· = 0)) (X := (· = 3)) (fun v => v = 0) (fun _ h => h)
      (by decide +kernel) (fun _ _ _ _ h => h.elim)
  have s₁ : ∀ r x, r = (0 : Fin 4) → x = 3 → ¬ Walk pairGraph (fun _ => True) r x :=
    safe_of_labelling (R := (· = 0)) (X := (· = 3)) (fun v => v = 0 ∨ v = 1)
      (fun _ h => Or.inl h) (by decide +kernel) (by decide +kernel)
  have n₀ : ¬ P 1 2 := fun hp => by
    obtain ⟨r, x, hr, hx, hw⟩ := (hP _ s₀ 1 2).mpr hp
    exact safe_of_labelling (E := AddEdge (fun _ _ => False) 1 2) (ex := fun _ => True)
      (R := (· = 0)) (X := (· = 3)) (fun v => v = 0) (fun _ h => h) (by decide +kernel)
      (by decide +kernel) r x hr hx hw
  exact n₀ ((hP _ s₁ 1 2).mp ⟨0, 3, rfl, rfl,
    Walk.step trivial (Or.inl (Or.inl ⟨rfl, rfl⟩))
      (Walk.step trivial (Or.inr ⟨rfl, rfl⟩)
        (Walk.step trivial (Or.inl (Or.inr ⟨rfl, rfl⟩)) (Walk.refl _)))⟩)

/-! ## Walks that stop at forbidden modules -/

/-- A no-path rule holds iff it holds when forbidden modules are not expanded. -/
theorem prune_forbidden (E : α → α → Prop) (ex R X : α → Prop) :
    (∀ r x, R r → X x → ¬ Walk E ex r x) ↔
      ∀ r x, R r → X x → ¬ Walk E (fun v => ex v ∧ ¬ X v) r x := by
  constructor
  · intro h r x hr hx hw
    exact h r x hr hx (Walk.mono (fun _ _ => id) (fun _ hv => hv.1) hw)
  · intro h r x hr hx hw
    -- no walk into `X` starts where no pruned walk into `X` starts
    have key : ∀ {u v}, Walk E ex u v → X v →
        (∀ y, X y → ¬ Walk E (fun v => ex v ∧ ¬ X v) u y) → False := by
      intro u v hw
      induction hw with
      | refl u => exact fun hx hu => hu u hx (Walk.refl _)
      | @step p q w he hpq _ ih =>
        intro hx hp
        refine ih hx fun y hy hqy => ?_
        have hnp : ¬ X p := fun hxp => hp p hxp (Walk.refl _)
        exact hp y hy (Walk.step ⟨he, hnp⟩ hpq hqy)
    exact key hw hx fun y hy => h r y hr hy

/-! ## C3: stops -/

/-- A stopped rule: roots `R`, forbidden `X`, stops `Z`, and whether a root that is a stop
expands (`rootExpands`). A stop may lie in `X`. -/
structure StopRule (α : Type u) where
  R : α → Prop
  X : α → Prop
  Z : α → Prop
  rootExpands : Prop

namespace StopRule

/-- Modules the walk leaves. -/
def expand (s : StopRule α) (v : α) : Prop := ¬ s.Z v ∨ (s.rootExpands ∧ s.R v)

/-- No walk from a root to a forbidden module; a root counts as reached. -/
def Holds (s : StopRule α) (E : α → α → Prop) : Prop :=
  ∀ r x, s.R r → s.X x → ¬ Walk E s.expand r x

/-- No walk of at least one edge from a root to a forbidden module. -/
def HoldsPos (s : StopRule α) (E : α → α → Prop) : Prop :=
  ∀ r x, s.R r → s.X x → ∀ c, s.expand r → E r c → ¬ Walk E s.expand c x

/-- Admitted stops: stops outside `X` that do not expand. -/
def Admitted (s : StopRule α) (v : α) : Prop := s.Z v ∧ ¬ s.X v ∧ ¬ (s.rootExpands ∧ s.R v)

end StopRule

/-- Three labels. -/
inductive L3
  | zero
  | one
  | stop
  deriving DecidableEq

/-- A three-state certificate: `stop` exactly on admitted stops, roots `one` unless admitted
stops, forbidden modules `zero`, no edge from `one` to `zero`. -/
def Labelling3 (E : α → α → Prop) (s : StopRule α) (lab : α → L3) : Prop :=
  (∀ v, lab v = .stop ↔ s.Admitted v) ∧ (∀ r, s.R r → ¬ s.Admitted r → lab r = .one) ∧
    (∀ x, s.X x → lab x = .zero) ∧ (∀ a b, E a b → lab a = .one → lab b ≠ .zero)

/-- C3: a stopped rule holds iff a three-state certificate exists. -/
theorem stopped_iff_labelling3 (E : α → α → Prop) (s : StopRule α) :
    s.Holds E ↔ ∃ lab, Labelling3 E s lab := by
  constructor
  · intro h
    classical
    let t : α → Prop := fun v => ∃ r, s.R r ∧ Walk E s.expand r v
    refine ⟨fun v => if s.Admitted v then .stop else if t v then .one else .zero,
      fun v => ?_, fun r hr hna => ?_, fun x hx => ?_, fun a b hab ha => ?_⟩
    · by_cases hv : s.Admitted v
      · simp [hv]
      · by_cases ht : t v <;> simp [hv, ht]
    · have ht : t r := ⟨r, hr, Walk.refl r⟩
      simp [hna, ht]
    · have hna : ¬ s.Admitted x := fun hs => hs.2.1 hx
      have ht : ¬ t x := fun ⟨r, hr, hw⟩ => h r x hr hx hw
      simp [hna, ht]
    · by_cases hna : s.Admitted a
      · simp [hna] at ha
      by_cases hta : t a
      · obtain ⟨r, hr, hw⟩ := hta
        -- a reached module that is not an admitted stop is expanded or forbidden
        have hexp : s.expand a := by
          by_cases hz : s.Z a
          · by_cases hx : s.X a
            · exact absurd hw (h r a hr hx)
            · by_cases hre : s.rootExpands ∧ s.R a
              · exact Or.inr hre
              · exact absurd ⟨hz, hx, hre⟩ hna
          · exact Or.inl hz
        have htb : t b := ⟨r, hr, walk_snoc hw hexp hab⟩
        by_cases hnb : s.Admitted b <;> simp [hnb, htb]
      · simp [hna, hta] at ha
  · intro ⟨lab, hS, hR, hX, hE⟩ r x hr hx hw
    -- from a module not labelled `zero`, every walk ends off `zero`
    have key : ∀ {u v}, Walk E s.expand u v → lab u ≠ .zero → lab v ≠ .zero := by
      intro u v hw
      induction hw with
      | refl => exact id
      | @step p q w hp hpq _ ih =>
        intro hlp
        apply ih
        have hone : lab p = .one := by
          cases hl : lab p with
          | zero => exact absurd hl hlp
          | one => rfl
          | stop =>
            obtain ⟨hz, _, hre⟩ := (hS p).mp hl
            exact hp.elim (fun hnz => absurd hz hnz) (fun h => absurd h hre)
        exact hE p q hpq hone
    have hr0 : lab r ≠ .zero := fun h0 => by
      have hna : ¬ s.Admitted r := fun hs => by rw [(hS r).mpr hs] at h0; cases h0
      rw [hR r hr hna] at h0; cases h0
    exact key hw hr0 (hX x hx)

/-- A stopped rule holds iff it holds with its forbidden stops dropped from the stops. -/
theorem forbidden_stop_is_forbidden (E : α → α → Prop) (s : StopRule α) :
    s.Holds E ↔ ({ s with Z := fun v => s.Z v ∧ ¬ s.X v } : StopRule α).Holds E := by
  let s' : StopRule α := { s with Z := fun v => s.Z v ∧ ¬ s.X v }
  -- the two expansions agree off `X`
  have same : ∀ v, (s.expand v ∧ ¬ s.X v) ↔ (s'.expand v ∧ ¬ s.X v) := by
    intro v
    constructor
    · intro ⟨h, hx⟩
      exact ⟨h.elim (fun h => Or.inl fun hz => h hz.1) Or.inr, hx⟩
    · intro ⟨h, hx⟩
      exact ⟨h.elim (fun h => Or.inl fun hz => h ⟨hz, hx⟩) Or.inr, hx⟩
  refine (prune_forbidden E s.expand s.R s.X).trans
    (Iff.trans ?_ (prune_forbidden E s'.expand s.R s.X).symm)
  exact ⟨fun h r x hr hx hw =>
      h r x hr hx (Walk.mono (fun _ _ => id) (fun v hv => (same v).mpr hv) hw),
    fun h r x hr hx hw =>
      h r x hr hx (Walk.mono (fun _ _ => id) (fun v hv => (same v).mp hv) hw)⟩

/-- Two expansion conventions agree when both count the starting root as reached
(`Walk.refl`): expanding each root in its own walk, stop or not, and expanding every root
everywhere. -/
theorem root_expansion (E : α → α → Prop) (R X Z : α → Prop) :
    (∀ r x, R r → X x → ¬ Walk E (fun v => ¬ Z v ∨ v = r) r x) ↔
      ({ R := R, X := X, Z := Z, rootExpands := True } : StopRule α).Holds E := by
  constructor
  · intro h
    obtain ⟨t, hR, hX, hE⟩ := (closure_iff_labelling E (ι := α) (fun i r => R i ∧ r = i)
      (fun _ => X) (fun i v => ¬ Z v ∨ v = i)).mp
      (fun i r x ⟨hi, hri⟩ hx => by subst hri; exact h r x hi hx)
    show ∀ r x, R r → X x → ¬ Walk E (fun v => ¬ Z v ∨ (True ∧ R v)) r x
    refine safe_of_labelling (fun v => ∃ i, R i ∧ t v i) (fun r hr => ⟨r, hr, hR r r ⟨hr, rfl⟩⟩)
      (fun x ⟨i, _, hti⟩ => hX i x hti) ?_
    intro a b ⟨i, hi, hta⟩ hexp hab
    cases hexp with
    | inl hz => exact ⟨i, hi, hE i a b hta (Or.inl hz) hab⟩
    | inr ha => exact ⟨a, ha.2, hE a a b (hR a a ⟨ha.2, rfl⟩) (Or.inr rfl) hab⟩
  · intro h r x hr hx hw
    exact h r x hr hx (Walk.mono (fun _ _ => id)
      (fun v hv => hv.elim Or.inl fun hvr => Or.inr ⟨trivial, hvr ▸ hr⟩) hw)

/-- `Holds` iff `HoldsPos` and no root is forbidden. -/
theorem holds_iff_pos (s : StopRule α) (E : α → α → Prop) :
    s.Holds E ↔ s.HoldsPos E ∧ ∀ r, s.R r → ¬ s.X r := by
  constructor
  · intro h
    exact ⟨fun r x hr hx _ he hrc hw => h r x hr hx (Walk.step he hrc hw),
      fun r hr hx => h r r hr hx (Walk.refl r)⟩
  · intro ⟨hp, hn⟩ r x hr hx hw
    cases hw with
    | refl => exact hn r hr hx
    | step he hrc hw => exact hp r x hr hx _ he hrc hw

/-- Where no root is forbidden, `Holds` iff `HoldsPos`. -/
theorem holds_iff_pos_of (s : StopRule α) (E : α → α → Prop) (hn : ∀ r, s.R r → ¬ s.X r) :
    s.Holds E ↔ s.HoldsPos E :=
  (holds_iff_pos s E).trans ⟨fun h => h.1, fun h => ⟨h, hn⟩⟩

/-- One module, both root and forbidden. -/
abbrev rootForbidden : StopRule (Fin 1) :=
  { R := (· = 0), X := (· = 0), Z := fun _ => False, rootExpands := False }

/-- On `rootForbidden` with no imports, `Holds` fails (by the empty walk) and `HoldsPos`
holds. -/
theorem root_exempt_differs :
    ¬ rootForbidden.Holds (fun _ _ => False) ∧ rootForbidden.HoldsPos (fun _ _ => False) :=
  ⟨fun h => h 0 0 rfl rfl (Walk.refl 0), fun _ _ _ _ _ _ hrc _ => hrc⟩

/-- Root `0` forbidden, imports `0 → 1 → 0`. -/
abbrev cycleRoot : StopRule (Fin 2) :=
  { R := (· = 0), X := (· = 0), Z := fun _ => False, rootExpands := False }

/-- On `cycleRoot`, `HoldsPos` and `Holds` both fail. -/
theorem returning_walk_refused :
    ¬ cycleRoot.HoldsPos (fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
      ¬ cycleRoot.Holds (fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := by
  have hp : ¬ cycleRoot.HoldsPos (fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) := fun h =>
    h 0 0 rfl rfl 1 (Or.inl fun h => h) (Or.inl ⟨rfl, rfl⟩)
      (Walk.step (Or.inl fun h => h) (Or.inr ⟨rfl, rfl⟩) (Walk.refl 0))
  exact ⟨hp, fun h => hp ((holds_iff_pos _ _).mp h).1⟩

/-- A three-state labelling with `stop` exactly on the stops, roots outside the stops `one`,
forbidden modules outside the stops `zero`, and no edge from `one` to `zero`. -/
def AdmitStops (E : α → α → Prop) (s : StopRule α) : Prop :=
  ∃ lab : α → L3, (∀ v, lab v = .stop ↔ s.Z v) ∧ (∀ r, s.R r → ¬ s.Z r → lab r = .one) ∧
    (∀ x, s.X x → ¬ s.Z x → lab x = .zero) ∧ (∀ a b, E a b → lab a = .one → lab b ≠ .zero)

/-- C3, weak form: labelling every stop admitted decides a stopped rule. -/
def EveryStopAdmitted : Prop :=
  ∀ (β : Type) (E : β → β → Prop) (s : StopRule β), s.Holds E ↔ AdmitStops E s

/-- A two-module gated stop: root `0` lacks the grant for the stop `1`. -/
abbrev gate : StopRule (Fin 2) :=
  { R := (· = 0), X := (· = 1), Z := (· = 1), rootExpands := False }

/-- The graph `0 → 1`. -/
abbrev gateEdge : Fin 2 → Fin 2 → Prop := AddEdge (fun _ _ => False) 0 1

/-- C3 witness on `gate`: the empty graph is safe; with `0 → 1` added, `AdmitStops` holds
and the rule does not. -/
theorem gated_stop_leak :
    gate.Holds (fun _ _ => False) ∧ AdmitStops gateEdge gate ∧ ¬ gate.Holds gateEdge := by
  refine ⟨safe_of_labelling (fun v => v = 0) (fun _ h => h) (by decide +kernel)
      (fun _ _ _ _ h => h.elim),
    ⟨fun v => if v = 0 then .one else .stop, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩, ?_⟩
  intro h
  exact h 0 1 rfl rfl (Walk.step (Or.inl (by decide +kernel)) (Or.inr ⟨rfl, rfl⟩) (Walk.refl _))

/-- C3 refuted at the label level. -/
theorem every_stop_admitted_fails : ¬ EveryStopAdmitted := fun h =>
  gated_stop_leak.2.2 ((h (Fin 2) gateEdge gate).mpr gated_stop_leak.2.1)

/-- C3 refuted at the rule level: on `Fin 2`, taking the stops out of the forbidden set
changes the verdict for some rule and graph. -/
theorem stops_not_admitted : ¬ ∀ (E : Fin 2 → Fin 2 → Prop) (s : StopRule (Fin 2)),
    s.Holds E ↔ ({ s with X := fun v => s.X v ∧ ¬ s.Z v } : StopRule (Fin 2)).Holds E :=
  fun h => gated_stop_leak.2.2 ((h gateEdge gate).mpr fun _ _ _ hx => absurd hx.1 hx.2)

/-! ## C4: a grant is a no-path condition from the roots that lack it -/

/-- A rule with one grant: no walk from a holder root reaches `X` other than `u`, and no walk
from another root reaches `X` or `u`. Walks expand where `ex` holds, so a walk goes past `u`
only if `ex u`. -/
def GrantHolds (E : α → α → Prop) (ex R X H : α → Prop) (u : α) : Prop :=
  ∀ r x, R r → ((X x ∧ x ≠ u) ∨ (x = u ∧ ¬ H r)) → ¬ Walk E ex r x

/-- C4: a grant holds iff no walk from a root reaches `X` other than `u` and no walk from a
root without the grant reaches `u`, both with expansion `ex`. -/
theorem grant_split (E : α → α → Prop) (ex R X H : α → Prop) (u : α) :
    GrantHolds E ex R X H u ↔
      (∀ r x, R r → X x → x ≠ u → ¬ Walk E ex r x) ∧ (∀ r, R r → ¬ H r → ¬ Walk E ex r u) := by
  constructor
  · intro h
    exact ⟨fun r x hr hx hxu => h r x hr (Or.inl ⟨hx, hxu⟩),
      fun r hr hh => h r u hr (Or.inr ⟨rfl, hh⟩)⟩
  · intro ⟨hb, hs⟩ r x hr hx
    cases hx with
    | inl hx => exact hb r x hr hx.1 hx.2
    | inr hx => obtain ⟨rfl, hh⟩ := hx; exact hs r hr hh

/-- C4: where the rule holds with `u` admitted, the grant holds iff no walk from a root that
lacks it reaches `u`. -/
theorem grant_iff_seal (E : α → α → Prop) (ex R X H : α → Prop) (u : α)
    (base : ∀ r x, R r → X x → x ≠ u → ¬ Walk E ex r x) :
    GrantHolds E ex R X H u ↔ ∀ r, R r → ¬ H r → ¬ Walk E ex r u :=
  (grant_split E ex R X H u).trans ⟨fun h => h.2, fun h => ⟨base, h⟩⟩

/-- Imports `1 → 2 → 3`, holder root `1`, `2` granted and a stop, `3` forbidden: the grant
holds with expansion "not `2`", and a walk expanding every module goes from `1` to `3`. -/
theorem granted_stop_stops :
    GrantHolds (fun a b => (a = (1 : Fin 4) ∧ b = 2) ∨ (a = 2 ∧ b = 3)) (fun v => v ≠ 2)
        (· = 1) (· = 3) (· = 1) 2 ∧
      Walk (fun a b => (a = (1 : Fin 4) ∧ b = 2) ∨ (a = 2 ∧ b = 3)) (fun _ => True) 1 3 := by
  refine ⟨(grant_split _ _ _ _ _ 2).mpr ⟨fun r x hr hx _ =>
      safe_of_labelling (R := (· = 1)) (X := (· = 3)) (fun v => v = 1 ∨ v = 2)
        (fun _ h => Or.inl h) (by decide +kernel) (by decide +kernel) r x hr hx,
      fun _ hr hh => absurd hr hh⟩, ?_⟩
  exact Walk.step trivial (Or.inl ⟨rfl, rfl⟩) (Walk.step trivial (Or.inr ⟨rfl, rfl⟩)
    (Walk.refl _))

/-- Like `GrantHolds`, except that for a holder root nothing reached from `u` is
forbidden. -/
def GrantDownward (E : α → α → Prop) (ex R X H : α → Prop) (u : α) : Prop :=
  ∀ r x, R r → ((X x ∧ ¬ (H r ∧ Walk E ex u x)) ∨ (x = u ∧ ¬ H r)) → ¬ Walk E ex r x

/-- C4, weak form: `GrantDownward` implies `GrantHolds`. -/
def GrantAdmitsBelow : Prop :=
  ∀ (β : Type) (E : β → β → Prop) (ex R X H : β → Prop) (u : β),
    GrantDownward E ex R X H u → GrantHolds E ex R X H u

/-- Holder root `0`, granted provider `1`, and `2`, which `1` imports and `0` may not reach. -/
abbrev provider : Fin 3 → Fin 3 → Prop := fun a b => (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- C4 refuted: on `0 → 1 → 2`, holder `0`, granted `1`, `X = {1, 2}`, the downward
reading holds and the grant does not. -/
theorem grant_admits_below_fails : ¬ GrantAdmitsBelow := by
  intro h
  have down : GrantDownward provider (fun _ => True) (· = 0) (fun v => v = 1 ∨ v = 2)
      (· = 0) 1 := by
    intro r x hr hx
    cases hx with
    | inl hx =>
      apply absurd ⟨hr, _⟩ hx.2
      cases hx.1 with
      | inl h1 => exact h1 ▸ Walk.refl _
      | inr h2 => exact h2 ▸ Walk.step trivial (Or.inr ⟨rfl, rfl⟩) (Walk.refl _)
    | inr hx => exact absurd hr hx.2
  exact h _ _ _ _ _ _ _ down 0 2 rfl (Or.inl ⟨Or.inr rfl, by decide +kernel⟩)
    (Walk.step trivial (Or.inl ⟨rfl, rfl⟩) (Walk.step trivial (Or.inr ⟨rfl, rfl⟩) (Walk.refl _)))

/-- Root `0` without the grant, stop `1`, granted `2`, imports `0 → 1 → 2`: the grant holds
with expansion "not `1`", and a walk expanding every module goes from `0` to `2`. -/
theorem seal_ignores_stops :
    GrantHolds provider (fun v => v ≠ 1) (· = 0) (fun _ => False) (fun _ => False) 2 ∧
      ¬ ∀ r x, r = (0 : Fin 3) → x = 2 → ¬ Walk provider (fun _ => True) r x := by
  refine ⟨(grant_iff_seal _ _ _ _ _ _ fun _ _ _ hx => hx.elim).mpr fun r hr _ =>
    safe_of_labelling (X := (· = 2)) (fun v => v = 0 ∨ v = 1) (fun _ h => Or.inl h)
      (by decide +kernel) (by decide +kernel) r 2 hr rfl, ?_⟩
  intro h
  exact h 0 2 rfl rfl
    (Walk.step trivial (Or.inl ⟨rfl, rfl⟩) (Walk.step trivial (Or.inr ⟨rfl, rfl⟩) (Walk.refl _)))

/-! ## C5: an executable checker -/

/-- A finite import graph: modules `Fin n`, imports as an edge list. -/
structure Graph (n : Nat) where
  edges : List (Fin n × Fin n)

/-- One resolved rule: roots, forbidden modules (gated stops included), stops, and whether a
root that is a stop still expands. -/
structure Rule (n : Nat) where
  root : Fin n → Bool
  bad : Fin n → Bool
  stop : Fin n → Bool
  rootExpands : Bool := false

variable {n : Nat}

def Graph.Edge (g : Graph n) (a b : Fin n) : Prop := (a, b) ∈ g.edges

/-- `g` with the import `a → b` added. -/
def Graph.add (g : Graph n) (a b : Fin n) : Graph n := ⟨(a, b) :: g.edges⟩

def Rule.expand (r : Rule n) (v : Fin n) : Bool := !r.stop v || (r.rootExpands && r.root v)

def Rule.Expand (r : Rule n) (v : Fin n) : Prop := r.expand v = true

/-- No walk from a root to a forbidden module; a root counts as reached. -/
def Safe (g : Graph n) (r : Rule n) : Prop :=
  ∀ s x, r.root s = true → r.bad x = true → ¬ Walk g.Edge r.Expand s x

/-- Some walk from a root to a forbidden module. -/
def Unsafe (g : Graph n) (r : Rule n) : Prop :=
  ∃ s x, r.root s = true ∧ r.bad x = true ∧ Walk g.Edge r.Expand s x

theorem Safe.not_unsafe {g : Graph n} {r : Rule n} (h : Safe g r) : ¬ Unsafe g r :=
  fun ⟨s, x, hs, hx, hw⟩ => h s x hs hx hw

/-- The rule as a `StopRule`, for C3. -/
def Rule.toStop (r : Rule n) : StopRule (Fin n) :=
  ⟨fun v => r.root v = true, fun v => r.bad v = true, fun v => r.stop v = true,
    r.rootExpands = true⟩

theorem safe_iff_holds (g : Graph n) (r : Rule n) : Safe g r ↔ r.toStop.Holds g.Edge := by
  have e : ∀ v, r.Expand v ↔ r.toStop.expand v := fun v => by
    show (!r.stop v || (r.rootExpands && r.root v)) = true ↔
      ¬ r.stop v = true ∨ (r.rootExpands = true ∧ r.root v = true)
    cases r.stop v <;> cases r.rootExpands <;> cases r.root v <;> decide +kernel
  exact ⟨fun h s x hs hx hw => h s x hs hx (Walk.mono (fun _ _ => id) (fun v => (e v).mpr) hw),
    fun h s x hs hx hw => h s x hs hx (Walk.mono (fun _ _ => id) (fun v => (e v).mp) hw)⟩

/-- The checker: seeds and avoidance in one pass over the modules, respect in one pass over
the edges. No walk, no search. -/
def check (c : Fin n → Bool) (g : Graph n) (r : Rule n) : Bool :=
  (List.finRange n).all (fun v => (!r.root v || c v) && !(c v && r.bad v)) &&
    g.edges.all (fun e => !(c e.1 && r.expand e.1) || c e.2)

/-- `List.all` by membership. -/
theorem all_true {β : Type} (p : β → Bool) : ∀ l : List β, l.all p = true ↔ ∀ x ∈ l, p x = true
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | a :: l => by
    show (p a && l.all p) = true ↔ _
    rw [Bool.and_eq_true, all_true p l]
    constructor
    · intro ⟨ha, hl⟩ x hx
      cases hx with
      | head => exact ha
      | tail _ hx => exact hl x hx
    · intro h; exact ⟨h a (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩

theorem node_ok (a b d : Bool) :
    ((!a || b) && !(b && d)) = true ↔ (a = true → b = true) ∧ (b = true → d = false) := by
  cases a <;> cases b <;> cases d <;> decide +kernel

theorem edge_ok (a e b : Bool) : (!(a && e) || b) = true ↔ (a = true → e = true → b = true) := by
  cases a <;> cases e <;> cases b <;> decide +kernel

/-- `check` is exactly the three conditions of `closure_iff_labelling` for one rule. -/
theorem check_iff (c : Fin n → Bool) (g : Graph n) (r : Rule n) :
    check c g r = true ↔
      (∀ v, r.root v = true → c v = true) ∧ (∀ v, c v = true → r.bad v = false) ∧
        (∀ a b, g.Edge a b → c a = true → r.Expand a → c b = true) := by
  unfold check
  rw [Bool.and_eq_true, all_true, all_true]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun v hv => ((node_ok _ _ _).mp (h1 v (List.mem_finRange v))).1 hv,
      fun v hv => ((node_ok _ _ _).mp (h1 v (List.mem_finRange v))).2 hv,
      fun a b hab ha he => (edge_ok _ _ _).mp (h2 (a, b) hab) ha he⟩
  · intro ⟨hR, hX, hE⟩
    exact ⟨fun v _ => (node_ok _ _ _).mpr ⟨hR v, hX v⟩,
      fun e he => (edge_ok _ _ _).mpr (hE e.1 e.2 he)⟩

/-- The single-rule instance of `closure_iff_labelling` over a graph. -/
theorem labelling_iff_safe (g : Graph n) (r : Rule n) :
    Safe g r ↔ ∃ t : Fin n → Unit → Prop,
      (∀ (i : Unit) s, r.root s = true → t s i) ∧ (∀ (i : Unit) x, t x i → ¬ r.bad x = true) ∧
        (∀ (i : Unit) a b, t a i → r.Expand a → g.Edge a b → t b i) :=
  ⟨fun h => (closure_iff_labelling g.Edge (fun _ s => r.root s = true) (fun _ x => r.bad x = true)
      (fun _ => r.Expand)).mp fun _ => h,
    fun h => (closure_iff_labelling g.Edge (fun _ s => r.root s = true)
      (fun _ x => r.bad x = true) (fun _ => r.Expand)).mpr h ()⟩

/-- C5 soundness: a passing certificate proves the rule. -/
theorem check_sound {c : Fin n → Bool} {g : Graph n} {r : Rule n} (h : check c g r = true) :
    Safe g r := by
  obtain ⟨hR, hX, hE⟩ := (check_iff c g r).mp h
  exact (labelling_iff_safe g r).mpr ⟨fun v _ => c v = true, fun _ v hv => hR v hv,
    fun _ v hc hb => Bool.false_ne_true ((hX v hc).symm.trans hb),
    fun _ a b ha he hab => hE a b hab ha he⟩

/-- C5 completeness, existence half: every safe graph on `Fin n` has a passing certificate
(classical proof). -/
theorem check_complete {g : Graph n} {r : Rule n} (h : Safe g r) : ∃ c, check c g r = true := by
  obtain ⟨t, hR, hX, hE⟩ := (labelling_iff_safe g r).mp h
  classical
  refine ⟨fun v => decide (t v ()), (check_iff _ g r).mpr ⟨?_, ?_, ?_⟩⟩
  · intro v hv; exact decide_eq_true (hR () v hv)
  · intro v hv
    cases hb : r.bad v
    · rfl
    · exact absurd hb (hX () v (of_decide_eq_true hv))
  · intro a b hab ha he; exact decide_eq_true (hE () a b (of_decide_eq_true ha) he hab)

/-- `c` is exactly the reach set: the modules some walk from a root reaches. -/
def IsReach (g : Graph n) (r : Rule n) (c : Fin n → Bool) : Prop :=
  ∀ v, c v = true ↔ ∃ s, r.root s = true ∧ Walk g.Edge r.Expand s v

/-- If `c` is the reach set, `check c g r = true` iff the graph is safe. -/
theorem check_reach_iff {g : Graph n} {r : Rule n} {c : Fin n → Bool} (hc : IsReach g r c) :
    check c g r = true ↔ Safe g r := by
  refine ⟨check_sound, fun h => (check_iff c g r).mpr ⟨?_, ?_, ?_⟩⟩
  · intro v hv; exact (hc v).mpr ⟨v, hv, Walk.refl v⟩
  · intro v hv
    obtain ⟨s, hs, hw⟩ := (hc v).mp hv
    cases hb : r.bad v
    · rfl
    · exact absurd hw (h s v hs hb)
  · intro a b hab ha he
    obtain ⟨s, hs, hw⟩ := (hc a).mp ha
    exact (hc b).mpr ⟨s, hs, walk_snoc hw he hab⟩

/-- The reach set exists for every graph and rule (classically). -/
theorem reach_exists (g : Graph n) (r : Rule n) : ∃ c, IsReach g r c := by
  classical
  exact ⟨fun v => decide (∃ s, r.root s = true ∧ Walk g.Edge r.Expand s v),
    fun _ => decide_eq_true_iff⟩

/-- Certificates as bit masks, for enumeration. -/
def ofMask (m : Nat) (v : Fin n) : Bool := m.testBit v.val

/-- The masks below `2 ^ n` whose certificate passes. -/
def passing (g : Graph n) (r : Rule n) : List Nat :=
  (List.range (2 ^ n)).filter fun m => check (ofMask m) g r

/-- Three modules, root `0`, forbidden `2`, no stops. -/
def r02 : Rule 3 := { root := (· == 0), bad := (· == 2), stop := fun _ => false }

def g0 : Graph 3 := ⟨[]⟩
def g01 : Graph 3 := ⟨[(0, 1)]⟩
def g12 : Graph 3 := ⟨[(1, 2)]⟩
def g012 : Graph 3 := ⟨[(0, 1), (1, 2)]⟩

/-- C5 on three modules, root `0`, forbidden `2`, the passing masks: empty graph `{0}` and
`{0, 1}`; `0 → 1`: `{0, 1}`; `1 → 2`: `{0}`; both: none. -/
theorem three_module_certs :
    passing g0 r02 = [1, 3] ∧ passing g01 r02 = [3] ∧ passing g12 r02 = [1] ∧
      passing g012 r02 = [] := by
  decide +kernel

/-- Mask `0` fails `check` on the empty three-module graph, which is safe. -/
theorem mask0_fails_on_safe : check (ofMask 0) g0 r02 = false ∧ Safe g0 r02 :=
  ⟨by decide +kernel, check_sound (c := ofMask 1) (by decide +kernel)⟩

/-- Every certificate, mask or not, fails on the union: it is unsafe. -/
theorem union_refused (c : Fin 3 → Bool) : check c g012 r02 = false := by
  cases h : check c g012 r02
  · rfl
  · exact absurd ⟨0, 2, rfl, rfl, Walk.step rfl (List.Mem.head _)
      (Walk.step rfl (List.Mem.tail _ (List.Mem.head _)) (Walk.refl _))⟩
      (check_sound h).not_unsafe

/-- Four modules, imports `1 → 2 → 3`: `0` a root without the grant, `1` a holder root, `2`
the gate, `3` below the gate. -/
def gGate : Graph 4 := ⟨[(1, 2), (2, 3)]⟩

/-- The rule of roots without the grant: the gate is a forbidden stop. -/
def nonHolder : Rule 4 := { root := (· == 0), bad := fun v => v == 2 || v == 3, stop := (· == 2) }

/-- The rule of holder roots: the gate is an admitted stop. -/
def holder : Rule 4 := { root := (· == 1), bad := (· == 3), stop := (· == 2) }

/-- The gate's own rule: root and stop `2`, forbidden `3`; `expandRoot` lets the root
expand though it is a stop. -/
def reentry (expandRoot : Bool) : Rule 4 :=
  { root := (· == 2), bad := (· == 3), stop := (· == 2), rootExpands := expandRoot }

/-- The rule with the stops removed from the forbidden set. -/
def Rule.admitStops (r : Rule n) : Rule n := { r with bad := fun v => r.bad v && !r.stop v }

/-- C5 on the gate graph, the passing masks: non-holders `{0}`; after adding `0 → 2` none,
and `{0, 2}`, `{0, 1, 2}` with the stops removed from the forbidden set; holders `{1, 2}`,
`{0, 1, 2}`; the gate's own rule, root not expanded: `{2}`, `{0, 2}`, `{1, 2}`, `{0, 1, 2}`;
root expanded: none. -/
theorem stop_example_certs :
    passing gGate nonHolder = [1] ∧ passing (gGate.add 0 2) nonHolder = [] ∧
      passing (gGate.add 0 2) nonHolder.admitStops = [5, 7] ∧
      passing gGate holder = [6, 7] ∧ passing gGate (reentry false) = [4, 5, 6, 7] ∧
      passing gGate (reentry true) = [] := by
  decide +kernel

/-- After `0 → 2` every certificate, mask or not, fails the non-holders' rule. -/
theorem gate_refused (c : Fin 4 → Bool) : check c (gGate.add 0 2) nonHolder = false := by
  cases h : check c (gGate.add 0 2) nonHolder
  · rfl
  · exact absurd ⟨0, 2, rfl, rfl, Walk.step rfl (List.Mem.head _) (Walk.refl _)⟩
      (check_sound h).not_unsafe

/-! ## Models of the merci draft's rules -/

/-- Every module reached from a root, the root included, by a walk expanding modules in
`within` and not in `stop`, is in `within` or `stop`. Models the merci draft's `closure`
(README; `audit.rs` SHA-256 `2238f949...`). -/
def MerciClosure (g : Graph n) (roots within stop : Fin n → Bool) : Prop :=
  ∀ s x, roots s = true → Walk g.Edge (fun v => within v = true ∧ stop v = false) s x →
    (within x || stop x) = true

/-- The same rule as a `Rule`: forbidden is outside `within ∪ stop`, so every stop is
admitted, and a root that is a stop does not expand. -/
def Rule.ofClosure (roots within stop : Fin n → Bool) : Rule n :=
  { root := roots, bad := fun v => !(within v || stop v), stop := stop }

/-- `MerciClosure` and `Safe` of `Rule.ofClosure` agree: two definitions in this file. -/
theorem merci_closure (g : Graph n) (roots within stop : Fin n → Bool) :
    MerciClosure g roots within stop ↔ Safe g (Rule.ofClosure roots within stop) := by
  have hex : ∀ v, ((Rule.ofClosure roots within stop).Expand v ∧
      ¬ (Rule.ofClosure roots within stop).bad v = true) ↔
      (within v = true ∧ stop v = false) := fun v => by
    show ((!stop v || (false && roots v)) = true ∧ ¬ (!(within v || stop v)) = true) ↔ _
    cases within v <;> cases stop v <;> cases roots v <;> decide +kernel
  refine Iff.trans ?_ (prune_forbidden g.Edge _ (fun v => roots v = true)
    (fun v => (Rule.ofClosure roots within stop).bad v = true)).symm
  constructor
  · intro h s x hs hx hw
    have hin := h s x hs (Walk.mono (fun _ _ => id) (fun v hv => (hex v).mp hv) hw)
    revert hin hx
    show (!(within x || stop x)) = true → (within x || stop x) = true → False
    cases within x || stop x <;> decide +kernel
  · intro h s x hs hw
    cases hb : (within x || stop x)
    · refine absurd (Walk.mono (fun _ _ => id) (fun v hv => (hex v).mpr hv) hw) (h s x hs ?_)
      show (!(within x || stop x)) = true
      rw [hb]; rfl
    · rfl

/-- No module reached from a root, the root included, by a walk expanding modules outside
`forbid`, is in `forbid`. Models the merci draft's `seal` (README; `audit.rs` SHA-256
`2238f949...`). -/
def MerciSeal (g : Graph n) (roots forbid : Fin n → Bool) : Prop :=
  ∀ s x, roots s = true → Walk g.Edge (fun v => forbid v = false) s x → forbid x = false

/-- The same rule as a `Rule`: forbidden `forbid`, no stops. -/
def Rule.ofSeal (roots forbid : Fin n → Bool) : Rule n :=
  { root := roots, bad := forbid, stop := fun _ => false }

/-- `MerciSeal` and `Safe` of `Rule.ofSeal` agree: two definitions in this file. -/
theorem merci_seal (g : Graph n) (roots forbid : Fin n → Bool) :
    MerciSeal g roots forbid ↔ Safe g (Rule.ofSeal roots forbid) := by
  have hex : ∀ v, ((Rule.ofSeal roots forbid).Expand v ∧ ¬ forbid v = true) ↔
      forbid v = false := fun v => by
    show ((!false || (false && roots v)) = true ∧ ¬ forbid v = true) ↔ _
    cases forbid v <;> cases roots v <;> decide +kernel
  refine Iff.trans ?_ (prune_forbidden g.Edge _ (fun v => roots v = true)
    (fun v => forbid v = true)).symm
  constructor
  · intro h s x hs hx hw
    have := h s x hs (Walk.mono (fun _ _ => id) (fun v hv => (hex v).mp hv) hw)
    rw [hx] at this; cases this
  · intro h s x hs hw
    cases hb : forbid x
    · rfl
    · exact absurd (Walk.mono (fun _ _ => id) (fun v hv => (hex v).mpr hv) hw) (h s x hs hb)

/-! ## C4 inside a closure: how a grant is rewritten -/

theorem ofClosure_expand (roots within stop : Fin n → Bool) (v : Fin n) :
    (Rule.ofClosure roots within stop).Expand v ↔ stop v = false := by
  show (!stop v || (false && roots v)) = true ↔ _
  cases stop v <;> cases roots v <;> decide +kernel

theorem ofClosure_bad (roots within stop : Fin n → Bool) (v : Fin n) :
    (Rule.ofClosure roots within stop).bad v = true ↔ (within v || stop v) = false := by
  show (!(within v || stop v)) = true ↔ _
  cases within v || stop v <;> decide +kernel

theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide +kernel

theorem and_not_iff (a b : Bool) : (a && !b) = true ↔ a = true ∧ b = false := by
  cases a <;> cases b <;> decide +kernel

theorem added_bad (w s : Bool) {v u : Fin n} :
    (w || decide (v = u) || s) = false ↔ (w || s) = false ∧ v ≠ u := by
  by_cases h : v = u <;> cases w <;> cases s <;> simp [h]

theorem removed_bad (w s : Bool) {v u : Fin n} :
    (w && !decide (v = u) || s && !decide (v = u)) = false ↔ (w || s) = false ∨ v = u := by
  by_cases h : v = u <;> cases w <;> cases s <;> simp [h]

theorem removed_stop (s : Bool) {v u : Fin n} :
    (s && !decide (v = u)) = false ↔ s = false ∨ v = u := by
  by_cases h : v = u <;> cases s <;> simp [h]

/-- C4 inside a closure: `GrantHolds` with expansion "not in `stop`" and forbidden "outside
`within ∪ stop`" holds iff the holders' closure with `u` added to `within` and the other
roots' closure with `u` removed from `within` and `stop` are both safe. -/
theorem grant_as_closures (g : Graph n) (roots within stop holders : Fin n → Bool)
    (u : Fin n) :
    GrantHolds g.Edge (fun v => stop v = false) (fun v => roots v = true)
        (fun v => (within v || stop v) = false) (fun v => holders v = true) u ↔
      Safe g (Rule.ofClosure (fun v => roots v && holders v)
          (fun v => within v || decide (v = u)) stop) ∧
      Safe g (Rule.ofClosure (fun v => roots v && !holders v)
          (fun v => within v && !decide (v = u)) (fun v => stop v && !decide (v = u))) := by
  refine (grant_split _ _ _ _ _ u).trans ⟨fun ⟨hA, hB⟩ => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · intro s x hs hx hw
    obtain ⟨hr, _⟩ := (and_true_iff _ _).mp hs
    obtain ⟨hx', hxu⟩ := (added_bad _ _).mp ((ofClosure_bad _ _ _ x).mp hx)
    exact hA s x hr hx' hxu
      (Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mp hv) hw)
  · refine (prune_forbidden _ _ _ _).mpr fun s x hs hx hw => ?_
    obtain ⟨hr, hh⟩ := (and_not_iff _ _).mp hs
    have hnh : ¬ holders s = true := fun h => by rw [hh] at h; cases h
    -- off the forbidden set, the others' walk expands exactly the non-stops
    have hw' := Walk.mono (fun _ _ => id) (ex' := fun v => stop v = false) (fun v ⟨he, hnb⟩ => by
      have hvu : v ≠ u := fun hvu => hnb ((ofClosure_bad _ _ _ v).mpr
        ((removed_bad _ _).mpr (Or.inr hvu)))
      cases (removed_stop _).mp ((ofClosure_expand _ _ _ v).mp he) with
      | inl h => exact h
      | inr h => exact absurd h hvu) hw
    cases (removed_bad _ _).mp ((ofClosure_bad _ _ _ x).mp hx) with
    | inl hx' =>
      by_cases hxu : x = u
      · subst hxu; exact hB s hr hnh hw'
      · exact hA s x hr hx' hxu hw'
    | inr hxu => subst hxu; exact hB s hr hnh hw'
  · intro r x hr hx hxu hw
    cases hh : holders r
    · refine h₂ r x ((and_not_iff _ _).mpr ⟨hr, hh⟩)
        ((ofClosure_bad _ _ _ x).mpr ((removed_bad _ _).mpr (Or.inl hx))) ?_
      exact Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mpr
        ((removed_stop _).mpr (Or.inl hv))) hw
    · refine h₁ r x ((and_true_iff _ _).mpr ⟨hr, hh⟩)
        ((ofClosure_bad _ _ _ x).mpr ((added_bad _ _).mpr ⟨hx, hxu⟩)) ?_
      exact Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mpr hv) hw
  · intro r hr hnh hw
    have hh : holders r = false := by cases h : holders r; rfl; exact absurd h hnh
    refine h₂ r u ((and_not_iff _ _).mpr ⟨hr, hh⟩)
      ((ofClosure_bad _ _ _ u).mpr ((removed_bad _ _).mpr (Or.inr rfl))) ?_
    exact Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mpr
      ((removed_stop _).mpr (Or.inl hv))) hw

/-- If the closure with `u` added to `within` (all roots) and `Rule.ofSeal` of `u` from the
roots without the grant are both safe, the grant holds. -/
theorem grant_of_closure_and_seal (g : Graph n) (roots within stop holders : Fin n → Bool)
    (u : Fin n)
    (h₁ : Safe g (Rule.ofClosure roots (fun v => within v || decide (v = u)) stop))
    (h₂ : Safe g (Rule.ofSeal (fun v => roots v && !holders v) (fun v => decide (v = u)))) :
    GrantHolds g.Edge (fun v => stop v = false) (fun v => roots v = true)
      (fun v => (within v || stop v) = false) (fun v => holders v = true) u := by
  refine (grant_split _ _ _ _ _ u).mpr ⟨fun r x hr hx hxu hw => ?_, fun r hr hnh hw => ?_⟩
  · exact h₁ r x hr ((ofClosure_bad _ _ _ x).mpr ((added_bad _ _).mpr ⟨hx, hxu⟩))
      (Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mpr hv) hw)
  · have hh : holders r = false := by cases h : holders r; rfl; exact absurd h hnh
    exact h₂ r u ((and_not_iff _ _).mpr ⟨hr, hh⟩) (decide_eq_true rfl)
      (Walk.mono (fun _ _ => id) (fun _ _ => rfl) hw)

/-- If no stop is reached from `R` by the walk expanding non-stops, then no walk expanding
every module reaches `u` from `R` iff no walk expanding non-stops does. -/
theorem seal_without_stops (E : α → α → Prop) (R Z : α → Prop) (u : α)
    (nostop : ∀ r z, R r → Z z → ¬ Walk E (fun v => ¬ Z v) r z) :
    (∀ r, R r → ¬ Walk E (fun _ => True) r u) ↔ ∀ r, R r → ¬ Walk E (fun v => ¬ Z v) r u := by
  constructor
  · intro h r hr hw; exact h r hr (Walk.mono (fun _ _ => id) (fun _ _ => trivial) hw)
  · intro h r hr hw
    have key : ∀ {a b}, Walk E (fun _ => True) a b →
        (∀ z, Z z → ¬ Walk E (fun v => ¬ Z v) a z) → Walk E (fun v => ¬ Z v) a b := by
      intro a b hw
      induction hw with
      | refl => exact fun _ => Walk.refl _
      | @step p q w _ hpq _ ih =>
        intro hp
        have hnz : ¬ Z p := fun hz => hp p hz (Walk.refl _)
        exact Walk.step hnz hpq (ih fun z hz hqz => hp z hz (Walk.step hnz hpq hqz))
    exact h r hr (key hw fun z hz => nostop r z hr hz)

/-- If no root without the grant reaches a stop by the walk expanding non-stops, the grant
holds iff the closure with `u` added to `within` (all roots) and `Rule.ofSeal` of `u` from
the roots without the grant are both safe. -/
theorem grant_as_closure_and_seal (g : Graph n) (roots within stop holders : Fin n → Bool)
    (u : Fin n) (nostop : ∀ s z, roots s = true → holders s = false → stop z = true →
      ¬ Walk g.Edge (fun v => stop v = false) s z) :
    GrantHolds g.Edge (fun v => stop v = false) (fun v => roots v = true)
        (fun v => (within v || stop v) = false) (fun v => holders v = true) u ↔
      Safe g (Rule.ofClosure roots (fun v => within v || decide (v = u)) stop) ∧
      Safe g (Rule.ofSeal (fun v => roots v && !holders v) (fun v => decide (v = u))) := by
  have nf : ∀ v, (stop v = false) ↔ ¬ stop v = true := fun v => by cases stop v <;> decide +kernel
  have hseal := seal_without_stops g.Edge (fun s => roots s = true ∧ ¬ holders s = true)
    (fun v => stop v = true) u fun s z ⟨hr, hnh⟩ hz hw => nostop s z hr
      (by cases h : holders s; rfl; exact absurd h hnh) hz
      (Walk.mono (fun _ _ => id) (fun v hv => (nf v).mpr hv) hw)
  refine (grant_split _ _ _ _ _ u).trans ⟨fun ⟨hA, hB⟩ => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · intro s x hs hx hw
    obtain ⟨hx', hxu⟩ := (added_bad _ _).mp ((ofClosure_bad _ _ _ x).mp hx)
    exact hA s x hs hx' hxu
      (Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mp hv) hw)
  · intro s x hs hx hw
    obtain ⟨hr, hh⟩ := (and_not_iff _ _).mp hs
    have hxu : x = u := of_decide_eq_true hx
    subst hxu
    refine hseal.mpr (fun r ⟨hr', hnh'⟩ hw' => hB r hr' hnh'
      (Walk.mono (fun _ _ => id) (fun v hv => (nf v).mpr hv) hw')) s
      ⟨hr, fun h => by rw [hh] at h; cases h⟩ (Walk.mono (fun _ _ => id) (fun _ _ => trivial) hw)
  · intro r x hr hx hxu hw
    exact h₁ r x hr ((ofClosure_bad _ _ _ x).mpr ((added_bad _ _).mpr ⟨hx, hxu⟩))
      (Walk.mono (fun _ _ => id) (fun v hv => (ofClosure_expand _ _ _ v).mpr hv) hw)
  · intro r hr hnh hw
    have hh : holders r = false := by cases h : holders r; rfl; exact absurd h hnh
    refine hseal.mp (fun s ⟨hs, hns⟩ hws => ?_) r ⟨hr, hnh⟩
      (Walk.mono (fun _ _ => id) (fun v hv => (nf v).mp hv) hw)
    have hhs : holders s = false := by cases h : holders s; rfl; exact absurd h hns
    exact h₂ s u ((and_not_iff _ _).mpr ⟨hs, hhs⟩) (decide_eq_true rfl)
      (Walk.mono (fun _ _ => id) (fun _ _ => rfl) hws)

/-- Roots `0` (without the grant) and `1` (holder), `within` the roots, the gate `2` a stop,
granted to `1`; graphs from `gGate`. -/
def gRoots : Fin 4 → Bool := fun v => v == 0 || v == 1
def gStop : Fin 4 → Bool := (· == 2)
def gHolders : Fin 4 → Bool := (· == 1)

/-- On `gGate + 0 → 2`, with the stop `2` granted to `1`: the grant fails; the holders'
closure passes mask `{1, 2}`; the others' closure keeping `2` in `stop` passes mask `{0, 2}`;
with `2` removed from `stop` no mask passes. -/
theorem same_stops_leak :
    ¬ GrantHolds (gGate.add 0 2).Edge (fun v => gStop v = false) (fun v => gRoots v = true)
        (fun v => (gRoots v || gStop v) = false) (fun v => gHolders v = true) 2 ∧
      check (ofMask 6) (gGate.add 0 2) (Rule.ofClosure (fun v => gRoots v && gHolders v)
        (fun v => gRoots v || decide (v = 2)) gStop) = true ∧
      check (ofMask 5) (gGate.add 0 2) (Rule.ofClosure (fun v => gRoots v && !gHolders v)
        (fun v => gRoots v && !decide (v = 2)) gStop) = true ∧
      passing (gGate.add 0 2) (Rule.ofClosure (fun v => gRoots v && !gHolders v)
        (fun v => gRoots v && !decide (v = 2)) (fun v => gStop v && !decide (v = 2))) = [] := by
  refine ⟨fun h => h 0 2 (by decide +kernel) (Or.inr ⟨rfl, by decide +kernel⟩)
    (Walk.step (by decide +kernel) (List.Mem.head _) (Walk.refl _)), ?_⟩
  decide +kernel

/-- `0 → 1 → 2` on three modules. -/
def sealG : Graph 3 := ⟨[(0, 1), (1, 2)]⟩

/-- On `0 → 1 → 2`, root `0` without the grant, every module in `within`, stop `1`, `2`
granted to nobody: the grant holds, the closure with `2` added to `within` is safe, and
`Rule.ofSeal` of `2` from `0` is not. -/
theorem seal_overrefuses :
    GrantHolds sealG.Edge (fun v => (v == 1) = false) (fun v => (v == 0) = true)
        (fun v => (true || (v == 1)) = false) (fun _ => false = true) 2 ∧
      Safe sealG (Rule.ofClosure (· == 0) (fun v => true || decide (v = 2)) (· == 1)) ∧
      ¬ Safe sealG (Rule.ofSeal (fun v => (v == 0) && !false) (fun v => decide (v = 2))) := by
  refine ⟨(grant_as_closures sealG (· == 0) (fun _ => true) (· == 1) (fun _ => false) 2).mpr
      ⟨check_sound (c := ofMask 0) (by decide +kernel),
        check_sound (c := ofMask 3) (by decide +kernel)⟩,
    check_sound (c := ofMask 3) (by decide +kernel), fun h => ?_⟩
  exact h 0 2 rfl rfl (Walk.step rfl (List.Mem.head _)
    (Walk.step rfl (List.Mem.tail _ (List.Mem.head _)) (Walk.refl _)))

/-! ## C6: the incremental test -/

theorem Graph.edge_add {g : Graph n} {a b u v : Fin n} :
    (g.add a b).Edge u v ↔ AddEdge g.Edge a b u v := by
  unfold Graph.add Graph.Edge AddEdge
  rw [List.mem_cons, Prod.mk.injEq]
  exact Or.comm

theorem unsafe_add_iff (g : Graph n) (r : Rule n) (a b : Fin n) :
    Unsafe (g.add a b) r ↔
      ∃ s x, r.root s = true ∧ r.bad x = true ∧ Walk (AddEdge g.Edge a b) r.Expand s x :=
  ⟨fun ⟨s, x, hs, hx, hw⟩ =>
      ⟨s, x, hs, hx, Walk.mono (fun _ _ => Graph.edge_add.mp) (fun _ => id) hw⟩,
    fun ⟨s, x, hs, hx, hw⟩ =>
      ⟨s, x, hs, hx, Walk.mono (fun _ _ => Graph.edge_add.mpr) (fun _ => id) hw⟩⟩

/-- `F v` iff `v` is reached from a root and expanded; `B v` iff `v` reaches a forbidden
module. -/
def IsReachPair (g : Graph n) (r : Rule n) (F B : Fin n → Bool) : Prop :=
  (∀ v, F v = true ↔ (∃ s, r.root s = true ∧ Walk g.Edge r.Expand s v) ∧ r.Expand v) ∧
    (∀ v, B v = true ↔ ∃ x, r.bad x = true ∧ Walk g.Edge r.Expand v x)

/-- C6: on a safe graph, for `F`, `B` meeting `IsReachPair`, adding `a → b` breaks the rule
iff `F a && B b`. -/
theorem incremental {g : Graph n} {r : Rule n} {F B : Fin n → Bool} (safe : Safe g r)
    (hFB : IsReachPair g r F B) (a b : Fin n) :
    Unsafe (g.add a b) r ↔ (F a && B b) = true := by
  refine (unsafe_add_iff g r a b).trans ((add_edge g.Edge r.Expand (fun v => r.root v = true)
    (fun v => r.bad v = true) a b safe).trans ?_)
  rw [Bool.and_eq_true]
  constructor
  · intro ⟨h1, h2, h3⟩; exact ⟨(hFB.1 a).mpr ⟨h1, h2⟩, (hFB.2 b).mpr h3⟩
  · intro ⟨hF, hB⟩
    obtain ⟨h1, h2⟩ := (hFB.1 a).mp hF
    exact ⟨h1, h2, (hFB.2 b).mp hB⟩

/-- The pair exists for every graph and rule (classically). -/
theorem reach_pair_exists (g : Graph n) (r : Rule n) : ∃ F B, IsReachPair g r F B := by
  classical
  exact ⟨fun v => decide ((∃ s, r.root s = true ∧ Walk g.Edge r.Expand s v) ∧ r.Expand v),
    fun v => decide (∃ x, r.bad x = true ∧ Walk g.Edge r.Expand v x),
    fun _ => decide_eq_true_iff, fun _ => decide_eq_true_iff⟩

/-- On a safe graph where the `IsReachPair` sets `F`, `B` are both nonempty, any `F'`, `B'`
whose test is exact for every pair equal `F`, `B`. -/
theorem reach_pair_unique {g : Graph n} {r : Rule n} {F B F' B' : Fin n → Bool}
    (safe : Safe g r) (hFB : IsReachPair g r F B)
    (exact : ∀ a b, Unsafe (g.add a b) r ↔ (F' a && B' b) = true)
    {a₀ b₀ : Fin n} (ha₀ : F a₀ = true) (hb₀ : B b₀ = true) :
    (∀ v, F' v = F v) ∧ ∀ v, B' v = B v := by
  have key : ∀ a b, (F' a && B' b) = (F a && B b) := fun a b =>
    Bool.eq_iff_iff.mpr ((exact a b).symm.trans (incremental safe hFB a b))
  have h0 := key a₀ b₀
  rw [ha₀, hb₀, Bool.and_true, Bool.and_eq_true] at h0
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have := key v b₀
    rwa [h0.2, hb₀, Bool.and_true, Bool.and_true] at this
  · have := key a₀ v
    rwa [h0.1, ha₀, Bool.true_and, Bool.true_and] at this

/-- Any passing certificate fails at a breaking edge itself: `c a`, `a` expanded, not `c b`. -/
theorem cert_refuses_breaking {c : Fin n → Bool} {g : Graph n} {r : Rule n}
    (hc : check c g r = true) {a b : Fin n} (h : Unsafe (g.add a b) r) :
    c a = true ∧ r.expand a = true ∧ c b = false := by
  obtain ⟨hR, hX, hE⟩ := (check_iff c g r).mp hc
  obtain ⟨⟨s, hs, hsa⟩, hea, x, hx, hbx⟩ :=
    (add_edge g.Edge r.Expand (fun v => r.root v = true) (fun v => r.bad v = true) a b
      (check_sound hc)).mp ((unsafe_add_iff g r a b).mp h)
  have closed : Closed g.Edge r.Expand (fun v => c v = true) :=
    fun u v hu he huv => hE u v huv hu he
  refine ⟨walk_closed closed hsa (hR s hs), hea, ?_⟩
  cases hcb : c b
  · rfl
  · exact absurd ((hX x (walk_closed closed hbx hcb)).symm.trans hx) Bool.false_ne_true

/-- C6, weak form: any one passing certificate `c` gives the exact test, with `F = c ∧ expand`
and `B = ¬ c`. -/
def CertTestExact : Prop :=
  ∀ (n : Nat) (g : Graph n) (r : Rule n) (c : Fin n → Bool), check c g r = true →
    ∀ a b, Unsafe (g.add a b) r ↔ (c a && r.expand a && !c b) = true

/-- C6 refuted on the empty three-module graph: mask `{0}` passes, its test refuses `0 → 1`,
and adding `0 → 1` is safe. -/
theorem cert_test_inexact : ¬ CertTestExact := fun h => by
  have least := (h 3 g0 r02 (ofMask 1) (by decide +kernel) 0 1).mpr (by decide +kernel)
  exact (check_sound (c := ofMask 3) (by decide +kernel)).not_unsafe least

/-- Mask `{0, 1}` passes on the empty three-module graph, its test refuses `1 → 2`, and
adding `1 → 2` is safe. -/
theorem great_refuses_safe :
    (check (ofMask 3) g0 r02 && (ofMask (n := 3) 3 1 && r02.expand 1 && !ofMask (n := 3) 3 2))
        = true ∧
      Safe (g0.add 1 2) r02 :=
  ⟨by decide +kernel, check_sound (c := ofMask 1) (by decide +kernel)⟩

/-! ## C7: not every authorized root set is one capability demand (T8) -/

/-- Roots whose budget holds every capability in the demand `D`. -/
def extent {ρ κ : Type u} (cap : ρ → κ → Prop) (D : κ → Prop) (r : ρ) : Prop :=
  ∀ k, D k → cap r k

/-- The capabilities every root of `A` holds: the intersection of their budgets. -/
def meet {ρ κ : Type u} (cap : ρ → κ → Prop) (A : ρ → Prop) (k : κ) : Prop :=
  ∀ r, A r → cap r k

/-- C7 (T8): an authorized root set is one capability demand iff it equals the roots holding
the intersection of its budgets. -/
theorem t8 {ρ κ : Type u} (cap : ρ → κ → Prop) (A : ρ → Prop) :
    (∃ D, ∀ r, A r ↔ extent cap D r) ↔ ∀ r, A r ↔ extent cap (meet cap A) r := by
  constructor
  · intro ⟨D, hD⟩ r
    constructor
    · intro hr k hk; exact hk r hr
    · intro hr
      exact (hD r).mpr fun k hk => hr k fun r' hr' => (hD r').mp hr' k hk
  · intro h; exact ⟨meet cap A, h⟩

/-- Budgets `∅`, `{a}`, `{b}`, `{a, b}` for roots `0` to `3`; `a = 0`, `b = 1`. -/
abbrev budget (r : Fin 4) (k : Fin 2) : Prop :=
  (r = 1 ∧ k = 0) ∨ (r = 2 ∧ k = 1) ∨ r = 3

/-- A module gated by `a ∨ b`. -/
abbrev orGate (r : Fin 4) : Prop := budget r 0 ∨ budget r 1

/-- C7 witness: the `a ∨ b` gate fails the test; the intersection of its budgets is empty, so
root `0`, with no capability, holds it without being authorized. -/
theorem or_gate_not_demand : ¬ ∃ D : Fin 2 → Prop, ∀ r, orGate r ↔ extent budget D r := by
  intro h
  have h0 := ((t8 budget orGate).mp h 0).mpr (by unfold extent meet; decide +kernel)
  exact absurd h0 (by decide +kernel)

/-- C7, weak form refuted: not every authorized root set is one demand over the flags. -/
theorem not_every_root_set_is_one_demand :
    ¬ ∀ A : Fin 4 → Prop, ∃ D : Fin 2 → Prop, ∀ r, A r ↔ extent budget D r :=
  fun h => or_gate_not_demand (h orGate)

end ClosureLabels

#print axioms ClosureLabels.closure_iff_labelling
#print axioms ClosureLabels.safe_of_labelling
#print axioms ClosureLabels.walk_stuck
#print axioms ClosureLabels.labelling_sound
#print axioms ClosureLabels.add_edge
#print axioms ClosureLabels.no_fixed_envelope
#print axioms ClosureLabels.respect_alone_fails
#print axioms ClosureLabels.pair_alone_fails
#print axioms ClosureLabels.prune_forbidden
#print axioms ClosureLabels.stopped_iff_labelling3
#print axioms ClosureLabels.forbidden_stop_is_forbidden
#print axioms ClosureLabels.root_expansion
#print axioms ClosureLabels.holds_iff_pos
#print axioms ClosureLabels.holds_iff_pos_of
#print axioms ClosureLabels.root_exempt_differs
#print axioms ClosureLabels.returning_walk_refused
#print axioms ClosureLabels.gated_stop_leak
#print axioms ClosureLabels.every_stop_admitted_fails
#print axioms ClosureLabels.stops_not_admitted
#print axioms ClosureLabels.grant_split
#print axioms ClosureLabels.grant_iff_seal
#print axioms ClosureLabels.granted_stop_stops
#print axioms ClosureLabels.grant_admits_below_fails
#print axioms ClosureLabels.seal_ignores_stops
#print axioms ClosureLabels.safe_iff_holds
#print axioms ClosureLabels.check_iff
#print axioms ClosureLabels.check_sound
#print axioms ClosureLabels.check_complete
#print axioms ClosureLabels.check_reach_iff
#print axioms ClosureLabels.reach_exists
#print axioms ClosureLabels.three_module_certs
#print axioms ClosureLabels.mask0_fails_on_safe
#print axioms ClosureLabels.union_refused
#print axioms ClosureLabels.stop_example_certs
#print axioms ClosureLabels.gate_refused
#print axioms ClosureLabels.merci_closure
#print axioms ClosureLabels.merci_seal
#print axioms ClosureLabels.grant_as_closures
#print axioms ClosureLabels.grant_of_closure_and_seal
#print axioms ClosureLabels.seal_without_stops
#print axioms ClosureLabels.grant_as_closure_and_seal
#print axioms ClosureLabels.same_stops_leak
#print axioms ClosureLabels.seal_overrefuses
#print axioms ClosureLabels.incremental
#print axioms ClosureLabels.reach_pair_exists
#print axioms ClosureLabels.reach_pair_unique
#print axioms ClosureLabels.cert_refuses_breaking
#print axioms ClosureLabels.cert_test_inexact
#print axioms ClosureLabels.great_refuses_safe
#print axioms ClosureLabels.t8
#print axioms ClosureLabels.or_gate_not_demand
#print axioms ClosureLabels.not_every_root_set_is_one_demand
