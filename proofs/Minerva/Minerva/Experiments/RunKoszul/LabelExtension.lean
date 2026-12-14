import Minerva.Experiments.RunKoszul.EndingCells

/-!
# Preserving prefix labels when exchange legality grows

An enlargement keeps successful named transitions and declared squares. The
old run classes map to the new run classes at the same source and target.
This map can identify classes. A deterministic observation labels classes,
with the next label determined by the concrete state, current label and event.

The least forced equality on new classes also identifies equally labeled old
histories at a common target and propagates equality through common named
continuations. Its quotient realizes the old partition exactly when no forced
equality joins old labels distinguished at one target. A derivation of forced
equality certifies an observation constraint. Only equality of the underlying
run classes certifies a path of declared flips. The criterion gives no bound
on the size of a finite representation or the cost of finding a derivation.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LabelExtension

universe u v w z

variable {State : Type u} {Event : Type v}
variable {old new : Automaton State Event} {source : State}

/-- Enlarging legality leaves every successful old step and declaration available. -/
structure Enlargement (old new : Automaton State Event) : Prop where
  step : ∀ {s e t}, old.step s e = some t → new.step s e = some t
  declared : ∀ {s a b}, old.declared s a b → new.declared s a b

namespace Enlargement

variable (g : Enlargement old new)

include g in
theorem execute {s t : State} {word : List Event} (h : old.execute s word = some t) :
    new.execute s word = some t := by
  induction word generalizing s with
  | nil => exact h
  | cons e rest ih =>
    cases hs : old.step s e with
    | none => simp [Automaton.execute, hs] at h
    | some mid =>
      simpa [Automaton.execute, g.step hs] using
        (ih (s := mid) (by simpa [Automaton.execute, hs] using h))

def mapRun (r : Run old source) : Run new source := ⟨r.word, r.target, g.execute r.executed⟩

theorem mapFlip {r s : Run old source} (h : Flip old source r s) :
    Flip new source (g.mapRun r) (g.mapRun s) := by
  cases h with
  | swap head a b tail dec left right =>
    exact .swap (g.mapRun head) a b tail (g.declared dec) left right

theorem mapFlips {r s : Run old source} (h : Flips old source r s) :
    Flips new source (g.mapRun r) (g.mapRun s) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (g.mapFlip h)

def mapClass (x : RunClass old source) : RunClass new source :=
  Quotient.lift (fun r => RunClass.ofRun (g.mapRun r))
    (fun _ _ h => RunClass.eq_iff_flips.mpr (g.mapFlips h)) x

@[simp] theorem mapClass_ofRun (r : Run old source) :
    g.mapClass (RunClass.ofRun r) = RunClass.ofRun (g.mapRun r) := rfl

@[simp] theorem mapClass_target (x : RunClass old source) : (g.mapClass x).target = x.target := by
  induction x using Quotient.inductionOn with | _ r => rfl

theorem mapSnoc {p q : RunClass old source} {e : Event} (h : Snoc p e q) :
    Snoc (g.mapClass p) e (g.mapClass q) := by
  obtain ⟨r, t, step, rfl, rfl⟩ := h
  exact ⟨g.mapRun r, t, g.step step, rfl, rfl⟩

end Enlargement

/-- Equal labels at one concrete state give equal labels after the same legal event. -/
structure Observation (A : Automaton State Event) (source : State) (Label : Type w) where
  value : RunClass A source → Label
  deterministic : ∀ {x y p q : RunClass A source} {e : Event},
    x.target = y.target → value x = value y → Snoc x e p → Snoc y e q → value p = value q

/-- Evaluation on run classes enforces every declared square at every reachable base. -/
theorem Observation.square {A : Automaton State Event} {Label : Type w}
    (L : Observation A source Label) {base left right first second : RunClass A source} {a b : Event}
    (ha : Snoc base a left) (hab : Snoc left b first) (hb : Snoc base b right)
    (hba : Snoc right a second) (declared : A.declared base.target a b) :
    L.value first = L.value second :=
  congrArg L.value (Snoc.functional (Snoc.exchange ha hab hb declared) hba)

variable {OldLabel : Type w} (g : Enlargement old new) (L : Observation old source OldLabel)

/-- A derivation of equality forced on the *new* run classes. Their equality
already includes all paths of declared exchanges in the enlarged automaton. -/
inductive Merge : RunClass new source → RunClass new source → Prop
  | refl (x) : Merge x x
  | symm {x y} : Merge x y → Merge y x
  | trans {x y z} : Merge x y → Merge y z → Merge x z
  | oldLabel (x y : RunClass old source) (state : x.target = y.target)
      (equal : L.value x = L.value y) : Merge (g.mapClass x) (g.mapClass y)
  | snoc {x y p q} {e : Event} : Merge x y → Snoc x e p → Snoc y e q → Merge p q

theorem Merge.target_eq {x y : RunClass new source} (h : Merge g L x y) :
    x.target = y.target := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk
  | oldLabel x y state _ => simpa using state
  | snoc _ left right ih =>
    have step := left.target
    rw [ih] at step
    exact Option.some.inj (step.symm.trans right.target)

variable {NewLabel : Type z}

/-- The enlarged observation induces exactly the old equality partition at each state. -/
def Preserves (M : Observation new source NewLabel) : Prop :=
  ∀ x y : RunClass old source, x.target = y.target →
    (M.value (g.mapClass x) = M.value (g.mapClass y) ↔ L.value x = L.value y)

theorem Merge.sound {M : Observation new source NewLabel}
    (respects : ∀ x y : RunClass old source, x.target = y.target → L.value x = L.value y →
      M.value (g.mapClass x) = M.value (g.mapClass y))
    {x y : RunClass new source} (h : Merge g L x y) : M.value x = M.value y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk
  | oldLabel x y state equal => exact respects x y state equal
  | snoc heads left right ih => exact M.deterministic (heads.target_eq g L) ih left right

def mergeSetoid : Setoid (RunClass new source) where
  r := Merge g L
  iseqv := ⟨Merge.refl, Merge.symm, Merge.trans⟩

/-- A canonical deterministic observation, with fresh labels available for new classes. -/
def quotientObservation : Observation new source (Quotient (mergeSetoid g L)) where
  value := Quotient.mk (mergeSetoid g L)
  deterministic := fun _ same left right =>
    Quotient.sound (Merge.snoc (Quotient.exact same) left right)

theorem quotient_eq_iff {x y : RunClass new source} :
    (quotientObservation g L).value x = (quotientObservation g L).value y ↔ Merge g L x y :=
  ⟨Quotient.exact, @Quotient.sound _ (mergeSetoid g L) _ _⟩

/-- Every forced pair has equal values in every deterministic interpretation
respecting the old equalities. The quotient separates every other pair. -/
theorem merge_iff_all_observations {p q : RunClass new source} :
    Merge g L p q ↔ ∀ (Label : Type (max u v)) (M : Observation new source Label),
      (∀ x y : RunClass old source, x.target = y.target → L.value x = L.value y →
        M.value (g.mapClass x) = M.value (g.mapClass y)) → M.value p = M.value q := by
  refine ⟨fun h _ _ respects => h.sound g L respects, fun all => (quotient_eq_iff g L).mp ?_⟩
  exact all _ (quotientObservation g L) fun x y state same =>
    (quotient_eq_iff g L).mpr (.oldLabel x y state same)

def Conflict : Prop :=
  ∃ x y : RunClass old source, x.target = y.target ∧ L.value x ≠ L.value y ∧
    Merge g L (g.mapClass x) (g.mapClass y)

theorem Preserves.noConflict {M : Observation new source NewLabel} (ok : Preserves g L M) :
    ¬ Conflict g L := by
  rintro ⟨x, y, state, diff, forced⟩
  exact diff ((ok x y state).mp (forced.sound g L fun p q s => (ok p q s).mpr))

theorem quotient_preserves_iff : Preserves g L (quotientObservation g L) ↔ ¬ Conflict g L := by
  refine ⟨Preserves.noConflict g L, ?_⟩
  intro clean x y state
  rw [quotient_eq_iff]
  refine ⟨?_, Merge.oldLabel x y state⟩
  intro forced
  exact Classical.byContradiction fun diff => clean ⟨x, y, state, diff, forced⟩

/-- Any candidate label type obeys the obstruction. In its absence the quotient
in the universe of new run classes supplies an extension. -/
theorem exists_extension_iff :
    (∃ (Label : Type (max u v)) (M : Observation new source Label), Preserves g L M) ↔
      ¬ Conflict g L :=
  ⟨fun ⟨_, _, ok⟩ => ok.noConflict g L,
   fun clean => ⟨_, quotientObservation g L, (quotient_preserves_iff g L).mpr clean⟩⟩

end Minerva.Experiments.RunKoszul.EndingCells.LabelExtension

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Enlargement.mapClass_target' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Enlargement.mapClass_target

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Enlargement.mapSnoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Enlargement.mapSnoc

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Observation.square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Observation.square

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Merge.target_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Merge.target_eq

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Merge.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Merge.sound

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.quotient_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.quotient_eq_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.merge_iff_all_observations' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.merge_iff_all_observations

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Preserves.noConflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.Preserves.noConflict

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.quotient_preserves_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.quotient_preserves_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.exists_extension_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LabelExtension.exists_extension_iff
