import Minerva.Verification.PermittedObservationMachine

/-! Each residual class has a greatest cumulative frame. Compute its
two membership bits per dot by intersecting information from larger cuts. -/

namespace Minerva.Verification.DotMapRekey.Display.Permission

variable {D : Type} {R : State D → State D → Prop} {q r x : State D}

/-- A raise can be folded into a cut if it never changes a decision,
including after proposals which would themselves be rejected. -/
def Inert (R : State D → State D → Prop) (q x : State D) : Prop :=
  Residual R q (merge q x)

private theorem exchange (q x m : State D) :
    merge (merge q x) m = merge (merge q m) x := by
  funext d
  unfold merge
  cases q d <;> cases x d <;> cases m d <;> try rfl
  exact congrArg Cell.live (Subsingleton.elim _ _)

private theorem idle (q : State D) : merge q q = q := by
  funext d
  unfold merge
  cases q d <;> rfl

private theorem together {y : State D} (hx : Inert R q x) (hy : Inert R q y) :
    Inert R q (merge x y) := by
  intro m
  rw [← combine, combine (merge q x)]
  exact (hy m).trans (by rw [combine q y]; exact hx _)

private theorem inert_same (same : Residual R q r) (x : State D) :
    Inert R q x ↔ Inert R r x := by
  unfold Inert Residual
  apply forall_congr'
  intro m
  rw [combine, combine, same m, same (merge x m)]

variable [DecidableEq D]

/-- Raise one coordinate to live or to removed. -/
def raise (d : D) (remove : Bool) : State D :=
  fun e => if e = d then (if remove then .removed else live) else .unseen

/-- Every strictly larger cut contains a one-coordinate raise of q. -/
private theorem bigger (q m : State D) (ne : merge q m ≠ q) :
    ∃ d erase, merge q (raise d erase) ≠ q ∧
      merge (merge q (raise d erase)) m = merge q m := by
  obtain ⟨d, diff⟩ := Function.ne_iff.mp ne
  have change : (q d).merge (m d) ≠ q d := diff
  have choice : ∃ b : Bool, m d = (if b then .removed else live) := by
    cases h : m d with
    | unseen => cases qd : q d <;> simp [h, qd, Cell.merge] at change
    | live _ => exact ⟨false, rfl⟩
    | removed => exact ⟨true, rfl⟩
  obtain ⟨b, value⟩ := choice
  refine ⟨d, b, fun eq => change ?_, ?_⟩
  · simpa [merge, raise, ← value] using congrFun eq d
  · rw [combine]
    suffices merge (raise d b) m = m by rw [this]
    funext e
    by_cases same : e = d
    · subst e
      simp only [merge, raise, ↓reduceIte, ← value]
      exact congrFun (idle m) d
    · simp [merge, raise, same, Cell.merge]

/-- Backward table recurrence. Intersect the invisible raises of every
strict child and check this cut's own decision. Omitting denied children
would miss legal proposals that jump past them. -/
theorem inert_iff (R : State D → State D → Prop) (q x : State D) :
    Inert R q x ↔ (Harmless R q ↔ Harmless R (merge q x)) ∧
      ∀ d b, merge q (raise d b) ≠ q → Inert R (merge q (raise d b)) x := by
  constructor
  · intro h
    refine ⟨by simpa only [merge_empty] using h empty, ?_⟩
    intro d b _ m
    rw [exchange q (raise d b) x, combine, combine (merge q x)]
    exact h _
  · rintro ⟨here, children⟩ m
    rw [exchange]
    by_cases unchanged : merge q m = q
    · rwa [unchanged]
    obtain ⟨d, b, strict, absorbs⟩ := bigger q m unchanged
    have child := children d b strict m
    rwa [exchange _ x, absorbs] at child

/-- The two bits per dot stored by the compiler. -/
abbrev Flags (D : Type) := D → Bool → Bool

def Accurate (R : State D → State D → Prop) (q : State D) (bits : Flags D) : Prop :=
  ∀ d b, bits d b ↔ Inert R q (raise d b)

def representative (bits : Flags D) : State D :=
  fun d => if bits d true then .removed else if bits d false then live else .unseen

private def selected (r : State D) (ds : List D) : State D :=
  fun d => if d ∈ ds then r d else .unseen

private theorem inert_selected {bits : Flags D} (ok : Accurate R q bits) (ds : List D) :
    Inert R q (selected (representative bits) ds) := by
  induction ds with
  | nil =>
    have blank : selected (representative bits) [] = empty := by funext e; simp [selected, empty]
    intro m
    rw [blank, merge_empty]
  | cons d ds ih =>
    let put : State D := fun e => if e = d then representative bits d else .unseen
    have safe : Inert R q put := by
      by_cases remove : bits d true
      · have eq : put = raise d true := by funext e; simp [put, representative, raise, remove]
        exact eq.symm ▸ (ok d true).mp remove
      by_cases offer : bits d false
      · have eq : put = raise d false := by funext e; simp [put, representative, raise, remove, offer]
        exact eq.symm ▸ (ok d false).mp offer
      have eq : put = empty := by funext e; simp [put, representative, empty, remove, offer]
      intro m
      rw [eq, merge_empty]
    have eq : selected (representative bits) (d :: ds) =
        merge put (selected (representative bits) ds) := by
      funext e
      by_cases same : e = d
      · subst e
        by_cases mem : d ∈ ds <;> simp only [selected, List.mem_cons, true_or, ↓reduceIte,
          merge, put, mem] <;> cases representative bits d <;> rfl
      · simp [selected, same, merge, put, Cell.merge]
    rw [eq]
    exact together safe ih

private theorem trivial_raise (d : D) (b : Bool)
    (atD : q d = if b then .removed else live) : Inert R q (raise d b) := by
  have eq : merge q (raise d b) = q := by
    funext e
    by_cases same : e = d
    · subst e
      simp only [merge, raise, ↓reduceIte, ← atD]
      exact congrFun (idle q) d
    · simp only [merge, raise, if_neg same]
      cases q e <;> rfl
  intro m
  rw [eq]

private theorem extensive {bits : Flags D} (ok : Accurate R q bits) :
    merge q (representative bits) = representative bits := by
  funext d
  rw [merge]
  cases h : q d with
  | unseen => rfl
  | removed =>
    have seen := (ok d true).mpr (trivial_raise d true h)
    simp [representative, seen, Cell.merge]
  | live u =>
    have seen := (ok d false).mpr (trivial_raise d false (h.trans (congrArg Cell.live
      (Subsingleton.elim _ _))))
    have ueq : u = ((), ()) := Subsingleton.elim _ _
    cases erase : bits d true <;> simp [representative, seen, erase, ueq, Cell.merge, live]

/-- Compile any accurate table, whether built eagerly or on demand. -/
def fromFlags (ds : List D) (cover : ∀ d, d ∈ ds) (test : State D → Bool)
    (correct : ∀ q, test q ↔ Harmless R q) (table : State D → Flags D)
    (ok : ∀ q, Accurate R q (table q)) : Compiler R where
  test := test
  normal q := representative (table q)
  correct := correct
  preserves q := by
    have all : selected (representative (table q)) ds = representative (table q) := by
      funext d
      simp [selected, cover]
    have inert := inert_selected (ok q) ds
    unfold Inert at inert
    rw [all, extensive (ok q)] at inert
    exact fun m => (inert m).symm
  identifies q r same := by
    have eq : table q = table r := by
      funext d b
      exact Bool.eq_iff_iff.mpr (by rw [ok q, ok r, inert_same same])
    rw [eq]

/-- The two membership masks are nested. If an offer can change a
decision, its dot cannot be raised all the way to removed either. -/
theorem Accurate.nested {bits : Flags D} (ok : Accurate R q bits) (d : D)
    (removed : bits d true) : bits d false := by
  have h := (ok d true).mp removed
  have absorbs : merge (raise d true) (raise d false) = raise d true := by
    funext e
    by_cases eq : e = d <;> simp [merge, raise, eq, Cell.merge]
  apply (ok d false).mpr
  intro m
  have next := h (merge (raise d false) m)
  rw [← combine, ← combine (merge q _), combine q (raise d true) (raise d false), absorbs] at next
  exact (h m).trans next.symm

/-- Every member of the class lies below this same representative. -/
theorem Accurate.greatest {bits : Flags D} (ok : Accurate R q bits) (same : Residual R q r) :
    merge r (representative bits) = representative bits :=
  extensive (R := R) (fun d b => (ok d b).trans (inert_same same _))

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.inert_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.inert_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Accurate.nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Accurate.nested

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Accurate.greatest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Accurate.greatest
