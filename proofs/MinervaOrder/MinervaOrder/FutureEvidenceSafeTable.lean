import MinervaOrder.FutureEvidenceSafeDecision
import Mathlib.Data.Fintype.Sigma

/-!
# A finite table for safe profiles, in the extractable shape

A table `Tab` tabulates one profile and one display at a root world. Its data is
first-order: natural numbers, lists of Booleans and lists of natural numbers. Row `i`
describes the `i`-th arrow out of the root. `width` gives the number of values at its
endpoint. `mem` gives the members of the profile at the arrow, and `disp` the displayed values
there. An extension entry `(i, j, t)` records an arrow `g` after arrow `i` whose composite is
arrow `j`, with the transport `t` of value codes along `g`.

The check `checkSafe : Tab → Bool` reads the definition of `Safe` on the table: at each
displayed member `a` of row `i`, every extension `(i, j, t)` must have exactly the code `t[a]`
as the member set of row `j`. Well-formedness `WF` (lengths match and codes are in range) is
decidable (`decidableWF`); the check does not use it.

A tabulation of a profile `R` and a display `π` (`Tabulation`) relates a table to the
semantic data: an index for each arrow out of the root, an injective and surjective code for
the values at each arrow, membership and display rows that agree with `R` and the image of `π`,
and extension entries that are sound and complete for the arrows after each arrow. The main
theorem: for every tabulation, the Boolean is true exactly when the profile is safe
(`checkSafe_iff`). On finite data a tabulation exists (`tabulate`, `tabulation`) and its table is
well formed (`wf_tabulate`). So a profile is safe exactly when some table of it passes the
check (`safe_iff_exists_table`). This is the completion of the certificate grammar of
`FutureEvidenceSafeCertificate`: the merge profile has no certificate for the late display,
and its table passes (`merge_table_accepts`).

Identity extension entries. `WF` does not require them, and it does not need to. A
tabulation is complete for every arrow after every arrow (`Tabulation.ext_complete`), the
identity arrow included, so every tabulated table has an entry `(i, i, t)` for each row `i`
with `t` the identity on codes. The check is exact only relative to a tabulation, so a
requirement in `WF` would add nothing to `checkSafe_iff`.

Pins: concrete tables of P1, P2, P3 for the identity display of the injection diagram, and of
the merge profile for the late and the identity displays of `merging`. `decide` evaluates the
check and well-formedness on each (`tabP1_accepts`, `tabP2_rejects`, `tabP3_accepts`,
`tabMergeLate_accepts`, `tabMergeId_rejects`, and the `WF` pins). `decide` also proves that each
table is a tabulation of the computable copy of its profile from `FutureEvidenceSafeDecision`
(`q1Tab`, `q2Tab`, `q3Tab`, `mergeDLateTab`, `mergeDIdTab`). The equalities of the copies carry
these to the named profiles (`tabP1_tabulates`, `tabP2_tabulates`, `tabP3_tabulates`,
`tabMergeLate_tabulates`, `tabMergeId_tabulates`), so `checkSafe_iff` gives the safety verdicts
of the pins from the Boolean (`p2_not_safe_by_table`, `p3_safe_by_table`,
`merge_safe_late_by_table`, `merge_not_safe_id_by_table`).

Grammar and table. Both stay. The grammar of `FutureEvidenceSafeCertificate` is what an
elaborator emits, and it is sound. The table is the completion used by the checker. That the
thin leaf subsumes the other rules is a known property of the grammar, not a defect.

Claims: `checkSafe_iff` for every tabulation, existence of a well-formed tabulation on finite
data, the evaluated pins, and the pin tables as tabulations of the pin profiles. This is the
Lean specification of a validator for discard certificates at elaboration. Non-claims: no
complexity bound. No `Tab` producer and no Rust twin, until the map syntax decision P7 and the
certificate consumer P38 are decided and a caller exists; no Aeneas extraction.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceSafeDecision`. As in the other
modules of the family, the namespace is `FutureEvidence` followed by the rest of the module
name.
-/

namespace MinervaOrder.FutureEvidence.SafeTable

open CategoryTheory DiscardChart SafeCertificate SafeDecision

universe u

/-! ## The table and the check -/

/-- A finite table of one profile and one display at a root world. -/
structure Tab where
  /-- The number of values at the endpoint of each arrow out of the root. -/
  width : List Nat
  /-- The members of the profile at each arrow, by value code. -/
  mem : List (List Bool)
  /-- The displayed values at each arrow, by value code. -/
  disp : List (List Bool)
  /-- Extension entries `(i, j, t)`: an arrow after arrow `i` with composite arrow `j` and
  code transport `t`. -/
  ext : List (Nat × Nat × List Nat)
  deriving DecidableEq, Repr

namespace Tab

/-- The number of arrows out of the root. -/
def arrows (T : Tab) : Nat := T.width.length

/-- The number of values at the endpoint of arrow `i`. -/
def widthAt (T : Tab) (i : Nat) : Nat := T.width.getD i 0

/-- Membership of code `a` at arrow `i`. -/
def memAt (T : Tab) (i a : Nat) : Bool := (T.mem.getD i []).getD a false

/-- Display of code `a` at arrow `i`. -/
def dispAt (T : Tab) (i a : Nat) : Bool := (T.disp.getD i []).getD a false

end Tab

/-- The check of one extension entry at code `a` of arrow `i`. -/
def checkEntry (T : Tab) (i a : Nat) (e : Nat × Nat × List Nat) : Bool :=
  e.1 != i || (List.range (T.widthAt e.2.1)).all fun b => T.memAt e.2.1 b == (b == e.2.2.getD a 0)

/-- The check at code `a` of arrow `i`: a displayed member fixes every extension. -/
def checkValue (T : Tab) (i a : Nat) : Bool :=
  !(T.dispAt i a && T.memAt i a) || T.ext.all (checkEntry T i a)

/-- The safety check of a table. -/
def checkSafe (T : Tab) : Bool :=
  (List.range T.arrows).all fun i => (List.range (T.widthAt i)).all fun a => checkValue T i a

/-- Well-formedness: lengths match and codes are in range. -/
def WF (T : Tab) : Prop :=
  T.mem.length = T.arrows ∧ T.disp.length = T.arrows ∧
    (∀ i, i < T.arrows →
      (T.mem.getD i []).length = T.widthAt i ∧ (T.disp.getD i []).length = T.widthAt i) ∧
    ∀ e ∈ T.ext, e.1 < T.arrows ∧ e.2.1 < T.arrows ∧ e.2.2.length = T.widthAt e.1 ∧
      ∀ t ∈ e.2.2, t < T.widthAt e.2.1

/-- Well-formedness is decidable. -/
instance decidableWF (T : Tab) : Decidable (WF T) := by
  unfold WF
  infer_instance

/-! ## The check in logical form -/

private theorem beq_beq_iff (x : Bool) (b t : Nat) : (x == (b == t)) = true ↔ (x = true ↔ b = t) := by
  cases x <;> by_cases h : b = t <;> simp [h]

/-- The check holds exactly when every code of every arrow passes. -/
theorem checkSafe_eq_true_iff (T : Tab) :
    checkSafe T = true ↔ ∀ i, i < T.arrows → ∀ a, a < T.widthAt i → checkValue T i a = true := by
  simp [checkSafe, List.all_eq_true, List.mem_range]

/-- The check at one code in logical form. -/
theorem checkValue_eq_true_iff (T : Tab) (i a : Nat) :
    checkValue T i a = true ↔
      (T.dispAt i a = true → T.memAt i a = true → ∀ e ∈ T.ext, e.1 = i →
        ∀ b, b < T.widthAt e.2.1 → (T.memAt e.2.1 b = true ↔ b = e.2.2.getD a 0)) := by
  simp only [checkValue, checkEntry, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq, beq_beq_iff]
  constructor
  · rintro (h | h) disp mem e he first b hb
    · rcases h with h | h
      · simp [h] at disp
      · simp [h] at mem
    · exact ((h e he).resolve_left (not_not.mpr first)) b hb
  · intro h
    by_cases disp : T.dispAt i a = true
    · by_cases mem : T.memAt i a = true
      · exact Or.inr fun e he =>
          (em (e.1 = i)).elim (fun first => Or.inr (h disp mem e he first)) Or.inl
      · exact Or.inl (Or.inr (by simpa using mem))
    · exact Or.inl (Or.inl (by simpa using disp))

/-! ## Tabulations -/

variable {C : Type u} [Category.{u} C] {A X : C ⥤ Type u}

/-- A tabulation of a profile and a display by a table. -/
structure Tabulation (T : Tab) (π : X ⟶ A) {c : C} (R : Behavior A c) where
  /-- The row of each arrow out of the root. -/
  idx : ∀ {d : C}, (c ⟶ d) → Nat
  idx_lt : ∀ {d : C} (f : c ⟶ d), idx f < T.arrows
  idx_surj : ∀ i, i < T.arrows → ∃ (d : C) (f : c ⟶ d), idx f = i
  /-- The code of each value at an arrow. -/
  code : ∀ {d : C}, (c ⟶ d) → A.obj d → Nat
  code_lt : ∀ {d : C} (f : c ⟶ d) (a : A.obj d), code f a < T.widthAt (idx f)
  code_inj : ∀ {d : C} (f : c ⟶ d) (a b : A.obj d), code f a = code f b → a = b
  code_surj : ∀ {d : C} (f : c ⟶ d) (b : Nat), b < T.widthAt (idx f) → ∃ a, code f a = b
  mem_iff : ∀ {d : C} (f : c ⟶ d) (a : A.obj d), T.memAt (idx f) (code f a) = true ↔ a ∈ R.app f
  disp_iff : ∀ {d : C} (f : c ⟶ d) (a : A.obj d),
    T.dispAt (idx f) (code f a) = true ↔ ∃ x, π.app d x = a
  ext_complete : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e), ∃ t, (idx f, idx (f ≫ g), t) ∈ T.ext ∧
    ∀ a, t.getD (code f a) 0 = code (f ≫ g) (A.map g a)
  ext_sound : ∀ entry ∈ T.ext, ∀ {d : C} (f : c ⟶ d), idx f = entry.1 →
    ∃ (e : C) (g : d ⟶ e), idx (f ≫ g) = entry.2.1 ∧
      ∀ a, entry.2.2.getD (code f a) 0 = code (f ≫ g) (A.map g a)

/-- The check is exact: for every tabulation, the Boolean is true exactly when the profile is
safe. -/
theorem checkSafe_iff {T : Tab} {π : X ⟶ A} {c : C} {R : Behavior A c}
    (tab : Tabulation T π R) : checkSafe T = true ↔ Safe π R := by
  rw [checkSafe_eq_true_iff]
  constructor
  · intro check d f x member
    apply (restrict_eq_pure_iff R f (π.app d x)).mpr
    intro e g
    have value := (checkValue_eq_true_iff T _ _).mp
      (check (tab.idx f) (tab.idx_lt f) (tab.code f (π.app d x)) (tab.code_lt f _))
      ((tab.disp_iff f _).mpr ⟨x, rfl⟩) ((tab.mem_iff f _).mpr member)
    obtain ⟨t, entry, transport⟩ := tab.ext_complete f g
    have key := value _ entry rfl
    ext y
    rw [Finset.mem_singleton, ← tab.mem_iff (f ≫ g) y]
    rw [key _ (tab.code_lt (f ≫ g) y), transport]
    exact ⟨tab.code_inj _ _ _, fun same => congrArg _ same⟩
  · intro safe i hi b hb
    obtain ⟨d, f, rfl⟩ := tab.idx_surj i hi
    obtain ⟨y, rfl⟩ := tab.code_surj f b hb
    rw [checkValue_eq_true_iff]
    intro disp mem entry he first k hk
    obtain ⟨x, rfl⟩ := (tab.disp_iff f y).mp disp
    have member := (tab.mem_iff f _).mp mem
    obtain ⟨e, g, target, transport⟩ := tab.ext_sound entry he f first.symm
    have component := (restrict_eq_pure_iff R f _).mp (safe d f x member) e g
    rw [← target] at hk ⊢
    obtain ⟨z, rfl⟩ := tab.code_surj (f ≫ g) k hk
    rw [tab.mem_iff, component, Finset.mem_singleton, transport]
    exact ⟨fun same => congrArg _ same, tab.code_inj _ _ _⟩

/-! ## A tabulation on finite data -/

section Build

open Classical

variable [Fintype C] [∀ c d : C, Fintype (c ⟶ d)] [∀ d, Fintype (A.obj d)]

/-- The arrows out of a world. -/
abbrev RootArrow (c : C) := Σ d : C, (c ⟶ d)

/-- An enumeration of the arrows out of a world. -/
noncomputable def arrowEnum (c : C) : RootArrow c ≃ Fin (Fintype.card (RootArrow c)) :=
  Fintype.equivFin _

variable (A) in
/-- An enumeration of the values at a world. -/
noncomputable def valueEnum (d : C) : A.obj d ≃ Fin (Fintype.card (A.obj d)) :=
  Fintype.equivFin _

/-- The membership row of an arrow. -/
noncomputable def memRow {c : C} (R : Behavior A c) (s : RootArrow c) : List Bool :=
  List.ofFn fun b => decide ((valueEnum A s.1).symm b ∈ R.app s.2)

/-- The display row of an arrow. -/
noncomputable def dispRow (π : X ⟶ A) {c : C} (s : RootArrow c) : List Bool :=
  List.ofFn fun b => decide (∃ x, π.app s.1 x = (valueEnum A s.1).symm b)

variable (A) in
/-- The extension entry of an arrow after an arrow. -/
noncomputable def entry {c : C} (t : Σ s : RootArrow c, RootArrow s.1) : Nat × Nat × List Nat :=
  ((arrowEnum c t.1 : Nat), (arrowEnum c ⟨t.2.1, t.1.2 ≫ t.2.2⟩ : Nat),
    List.ofFn fun a => (valueEnum A t.2.1 (A.map t.2.2 ((valueEnum A t.1.1).symm a)) : Nat))

/-- The table of a profile and a display on finite data. -/
noncomputable def tabulate (π : X ⟶ A) {c : C} (R : Behavior A c) : Tab where
  width := List.ofFn fun i => Fintype.card (A.obj ((arrowEnum c).symm i).1)
  mem := List.ofFn fun i => memRow R ((arrowEnum c).symm i)
  disp := List.ofFn fun i => dispRow π ((arrowEnum c).symm i)
  ext := (Finset.univ : Finset (Σ s : RootArrow c, RootArrow s.1)).toList.map (entry A)

private theorem getD_ofFn {α : Type} {n : Nat} (F : Fin n → α) (k : Nat) (d : α) :
    (List.ofFn F).getD k d = if h : k < n then F ⟨k, h⟩ else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

private theorem getD_ofFn_fin {α : Type} {n : Nat} (F : Fin n → α) (k : Fin n) (d : α) :
    (List.ofFn F).getD k d = F k := by
  rw [getD_ofFn, dif_pos k.isLt]

variable (π : X ⟶ A) {c : C} (R : Behavior A c)

/-- The table has one row per arrow. -/
theorem tabulate_arrows : (tabulate π R).arrows = Fintype.card (RootArrow c) :=
  List.length_ofFn

/-- The width of a row is the number of values at the endpoint. -/
theorem tabulate_widthAt (s : RootArrow c) :
    (tabulate π R).widthAt (arrowEnum c s) = Fintype.card (A.obj s.1) := by
  change (List.ofFn _).getD _ 0 = _
  rw [getD_ofFn_fin, Equiv.symm_apply_apply]

/-- The membership row of the table. -/
theorem tabulate_memAt (s : RootArrow c) (a : A.obj s.1) :
    (tabulate π R).memAt (arrowEnum c s) (valueEnum A s.1 a) = decide (a ∈ R.app s.2) := by
  change ((List.ofFn _).getD _ []).getD _ false = _
  rw [getD_ofFn_fin]
  rw [Equiv.symm_apply_apply, memRow, getD_ofFn_fin, Equiv.symm_apply_apply]

/-- The display row of the table. -/
theorem tabulate_dispAt (s : RootArrow c) (a : A.obj s.1) :
    (tabulate π R).dispAt (arrowEnum c s) (valueEnum A s.1 a) =
      decide (∃ x, π.app s.1 x = a) := by
  change ((List.ofFn _).getD _ []).getD _ false = _
  rw [getD_ofFn_fin]
  rw [Equiv.symm_apply_apply, dispRow, getD_ofFn_fin, Equiv.symm_apply_apply]

/-- Membership in the extension list. -/
theorem mem_tabulate_ext (e : Nat × Nat × List Nat) :
    e ∈ (tabulate π R).ext ↔ ∃ t : Σ s : RootArrow c, RootArrow s.1, entry A t = e := by
  change e ∈ List.map (entry A) _ ↔ _
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]

/-- The transport of an entry at a code. -/
theorem entry_transport (t : Σ s : RootArrow c, RootArrow s.1) (a : A.obj t.1.1) :
    (entry A t).2.2.getD (valueEnum A t.1.1 a) 0 = valueEnum A t.2.1 (A.map t.2.2 a) := by
  change (List.ofFn _).getD _ 0 = _
  rw [getD_ofFn_fin, Equiv.symm_apply_apply]

/-- The tabulation of a profile and a display on finite data. -/
noncomputable def tabulation : Tabulation (tabulate π R) π R where
  idx f := arrowEnum c ⟨_, f⟩
  idx_lt f := by
    rw [tabulate_arrows]
    exact (arrowEnum c _).isLt
  idx_surj i hi := by
    rw [tabulate_arrows] at hi
    exact ⟨((arrowEnum c).symm ⟨i, hi⟩).1, ((arrowEnum c).symm ⟨i, hi⟩).2, by
      change ((arrowEnum c ((arrowEnum c).symm ⟨i, hi⟩) : Fin _) : Nat) = i
      rw [Equiv.apply_symm_apply]⟩
  code {d} _ a := valueEnum A d a
  code_lt f a := by
    rw [tabulate_widthAt]
    exact (valueEnum A _ a).isLt
  code_inj f a b same := (valueEnum A _).injective (Fin.ext same)
  code_surj f b hb := by
    rw [tabulate_widthAt] at hb
    exact ⟨(valueEnum A _).symm ⟨b, hb⟩, by rw [Equiv.apply_symm_apply]⟩
  mem_iff f a := by
    rw [tabulate_memAt π R ⟨_, f⟩ a, decide_eq_true_iff]
  disp_iff f a := by
    rw [tabulate_dispAt π R ⟨_, f⟩ a, decide_eq_true_iff]
  ext_complete {d e} f g := by
    refine ⟨(entry A ⟨⟨d, f⟩, ⟨e, g⟩⟩).2.2, (mem_tabulate_ext π R _).mpr ⟨⟨⟨d, f⟩, ⟨e, g⟩⟩, rfl⟩, ?_⟩
    intro a
    exact entry_transport ⟨⟨d, f⟩, ⟨e, g⟩⟩ a
  ext_sound e he {d} f first := by
    obtain ⟨t, rfl⟩ := (mem_tabulate_ext π R e).mp he
    have same : t.1 = ⟨d, f⟩ := (arrowEnum c).injective (Fin.ext first.symm)
    obtain ⟨s, e', g⟩ := t
    subst same
    exact ⟨e', g, rfl, fun a => entry_transport ⟨⟨d, f⟩, ⟨e', g⟩⟩ a⟩

/-- The table of finite data is well formed. -/
theorem wf_tabulate : WF (tabulate π R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (List.length_ofFn).trans (tabulate_arrows π R).symm
  · exact (List.length_ofFn).trans (tabulate_arrows π R).symm
  · intro i hi
    rw [tabulate_arrows] at hi
    have widths := tabulate_widthAt π R ((arrowEnum c).symm ⟨i, hi⟩)
    rw [Equiv.apply_symm_apply] at widths
    refine ⟨?_, ?_⟩
    · change ((List.ofFn _).getD _ []).length = _
      rw [getD_ofFn, dif_pos hi, widths]
      exact List.length_ofFn
    · change ((List.ofFn _).getD _ []).length = _
      rw [getD_ofFn, dif_pos hi, widths]
      exact List.length_ofFn
  · intro e he
    obtain ⟨⟨s, e', g⟩, rfl⟩ := (mem_tabulate_ext π R e).mp he
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [tabulate_arrows]
      exact (arrowEnum c s).isLt
    · rw [tabulate_arrows]
      exact (arrowEnum c _).isLt
    · change (List.ofFn _).length = (tabulate π R).widthAt (arrowEnum c s)
      rw [tabulate_widthAt]
      exact List.length_ofFn
    · intro t ht
      change t ∈ List.ofFn _ at ht
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp ht
      change _ < (tabulate π R).widthAt (arrowEnum c ⟨e', s.2 ≫ g⟩)
      rw [tabulate_widthAt]
      exact (valueEnum A e' _).isLt

/-- On finite data the table of a profile passes the check exactly when the profile is safe. -/
theorem checkSafe_tabulate : checkSafe (tabulate π R) = true ↔ Safe π R :=
  checkSafe_iff (tabulation π R)

/-- The completion: on finite data a profile is safe exactly when some table of it passes the
check. -/
theorem safe_iff_exists_table :
    Safe π R ↔ ∃ T : Tab, Nonempty (Tabulation T π R) ∧ WF T ∧ checkSafe T = true := by
  constructor
  · intro safe
    exact ⟨tabulate π R, ⟨tabulation π R⟩, wf_tabulate π R, (checkSafe_tabulate π R).mpr safe⟩
  · rintro ⟨T, ⟨tab⟩, -, check⟩
    exact (checkSafe_iff tab).mp check

end Build

/-! ## Pins -/

open RestrictedEvidence.Examples (World merging growing)

/-- The merge profile has no certificate for the late display, and its table passes. -/
theorem merge_table_accepts :
    IsEmpty (SafeCert lateDisplay merge) ∧ checkSafe (tabulate lateDisplay merge) = true :=
  ⟨merge_safe_without_cert.2, (checkSafe_tabulate lateDisplay merge).mpr merge_safe_late⟩

/-- The extension entries of the world `0 ⟶ 1` from the root `0`: row `0` is the identity
arrow, row `1` the arrow to `1`. -/
def injectionExt : List (Nat × Nat × List Nat) :=
  [(0, 0, [0]), (0, 1, [0]), (1, 1, [0, 1])]

/-- The table of P1 for the identity display. -/
def tabP1 : Tab := ⟨[1, 2], [[true], [true, false]], [[true], [true, true]], injectionExt⟩

/-- The table of P2 for the identity display. -/
def tabP2 : Tab := ⟨[1, 2], [[true], [true, true]], [[true], [true, true]], injectionExt⟩

/-- The table of P3 for the identity display. -/
def tabP3 : Tab := ⟨[1, 2], [[false], [false, true]], [[true], [true, true]], injectionExt⟩

/-- The extension entries of `merging` from the root `0`. -/
def mergingExt : List (Nat × Nat × List Nat) :=
  [(0, 0, [0, 1]), (0, 1, [0, 0]), (1, 1, [0])]

/-- The table of the merge profile for the late display. -/
def tabMergeLate : Tab := ⟨[2, 1], [[true, true], [true]], [[false, false], [true]], mergingExt⟩

/-- The table of the merge profile for the identity display. -/
def tabMergeId : Tab := ⟨[2, 1], [[true, true], [true]], [[true, true], [true]], mergingExt⟩

/-- The P1 table is well formed. -/
theorem tabP1_wf : WF tabP1 := by decide

/-- The P2 table is well formed. -/
theorem tabP2_wf : WF tabP2 := by decide

/-- The P3 table is well formed. -/
theorem tabP3_wf : WF tabP3 := by decide

/-- The late merge table is well formed. -/
theorem tabMergeLate_wf : WF tabMergeLate := by decide

/-- The identity merge table is well formed. -/
theorem tabMergeId_wf : WF tabMergeId := by decide

/-- The P1 table passes. -/
theorem tabP1_accepts : checkSafe tabP1 = true := by decide

/-- The P2 table fails. -/
theorem tabP2_rejects : checkSafe tabP2 = false := by decide

/-- The P3 table passes. -/
theorem tabP3_accepts : checkSafe tabP3 = true := by decide

/-- The late merge table passes. -/
theorem tabMergeLate_accepts : checkSafe tabMergeLate = true := by decide

/-- The identity merge table fails. -/
theorem tabMergeId_rejects : checkSafe tabMergeId = false := by decide

/-- A table without well-formed lengths is not well formed. -/
theorem short_not_wf : ¬ WF ⟨[1, 2], [[true]], [[true], [true, true]], injectionExt⟩ := by decide

/-- Complete extension entries from a form with the entry quantified over the list, which
`decide` can evaluate. -/
theorem ext_complete_of {T : Tab} {c : C} {idx : ∀ {d : C}, (c ⟶ d) → Nat}
    {code : ∀ {d : C}, (c ⟶ d) → A.obj d → Nat}
    (h : ∀ {d e : C} (f : c ⟶ d) (g : d ⟶ e), ∃ entry ∈ T.ext, entry.1 = idx f ∧
      entry.2.1 = idx (f ≫ g) ∧ ∀ a, entry.2.2.getD (code f a) 0 = code (f ≫ g) (A.map g a))
    {d e : C} (f : c ⟶ d) (g : d ⟶ e) : ∃ t, (idx f, idx (f ≫ g), t) ∈ T.ext ∧
      ∀ a, t.getD (code f a) 0 = code (f ≫ g) (A.map g a) := by
  obtain ⟨⟨i, j, t⟩, member, rfl, rfl, transport⟩ := h f g
  exact ⟨t, member, transport⟩

/-- The row of an arrow out of world `0`: its endpoint. -/
def worldIdx {d : World} (_ : (0 : World) ⟶ d) : Nat := d.val

/-- The value codes of the injection diagram: `()` at world `0`, `false` and `true` at
world `1`. -/
def injectionCode : {d : World} → ((0 : World) ⟶ d) → injection.obj d → Nat
  | ⟨0, _⟩, _, _ => 0
  | ⟨1, _⟩, _, b => Bool.toNat b

/-- The value codes of the merging diagram: `false` and `true` at world `0`, `()` at
world `1`. -/
def mergingCode : {d : World} → ((0 : World) ⟶ d) → merging.obj d → Nat
  | ⟨0, _⟩, _, b => Bool.toNat b
  | ⟨1, _⟩, _, _ => 0

/-- The P1 table tabulates Q1 for the identity display, by evaluation. -/
def q1Tab : Tabulation tabP1 (𝟙 injection) q1 where
  idx := worldIdx
  idx_lt := by decide
  idx_surj := by decide
  code := injectionCode
  code_lt := by decide
  code_inj := by decide
  code_surj := by decide
  mem_iff := by decide
  disp_iff := by decide
  ext_complete := ext_complete_of (by decide)
  ext_sound := by decide

/-- The P2 table tabulates Q2 for the identity display, by evaluation. -/
def q2Tab : Tabulation tabP2 (𝟙 injection) q2 where
  idx := worldIdx
  idx_lt := by decide
  idx_surj := by decide
  code := injectionCode
  code_lt := by decide
  code_inj := by decide
  code_surj := by decide
  mem_iff := by decide
  disp_iff := by decide
  ext_complete := ext_complete_of (by decide)
  ext_sound := by decide

/-- The P3 table tabulates Q3 for the identity display, by evaluation. -/
def q3Tab : Tabulation tabP3 (𝟙 injection) q3 where
  idx := worldIdx
  idx_lt := by decide
  idx_surj := by decide
  code := injectionCode
  code_lt := by decide
  code_inj := by decide
  code_surj := by decide
  mem_iff := by decide
  disp_iff := by decide
  ext_complete := ext_complete_of (by decide)
  ext_sound := by decide

/-- The late merge table tabulates the merge copy for the late display, by evaluation. -/
def mergeDLateTab : Tabulation tabMergeLate lateDisplay mergeD where
  idx := worldIdx
  idx_lt := by decide
  idx_surj := by decide
  code := mergingCode
  code_lt := by decide
  code_inj := by decide
  code_surj := by decide
  mem_iff := by decide
  disp_iff := by decide
  ext_complete := ext_complete_of (by decide)
  ext_sound := by decide

/-- The identity merge table tabulates the merge copy for the identity display, by evaluation. -/
def mergeDIdTab : Tabulation tabMergeId (𝟙 merging) mergeD where
  idx := worldIdx
  idx_lt := by decide
  idx_surj := by decide
  code := mergingCode
  code_lt := by decide
  code_inj := by decide
  code_surj := by decide
  mem_iff := by decide
  disp_iff := by decide
  ext_complete := ext_complete_of (by decide)
  ext_sound := by decide

/-- The P1 table tabulates P1. -/
def tabP1_tabulates : Tabulation tabP1 (𝟙 injection) p1 := q1Tab

/-- The P2 table tabulates P2. -/
def tabP2_tabulates : Tabulation tabP2 (𝟙 injection) p2 := q2_eq ▸ q2Tab

/-- The P3 table tabulates P3. -/
def tabP3_tabulates : Tabulation tabP3 (𝟙 injection) p3 := q3_eq ▸ q3Tab

/-- The late merge table tabulates the merge profile for the late display. -/
def tabMergeLate_tabulates : Tabulation tabMergeLate lateDisplay merge := mergeD_eq ▸ mergeDLateTab

/-- The identity merge table tabulates the merge profile for the identity display. -/
def tabMergeId_tabulates : Tabulation tabMergeId (𝟙 merging) merge := mergeD_eq ▸ mergeDIdTab

/-- P2 is not safe for the identity display: its table fails. -/
theorem p2_not_safe_by_table : ¬ Safe (𝟙 injection) p2 := by
  rw [← checkSafe_iff tabP2_tabulates, tabP2_rejects]
  exact Bool.false_ne_true

/-- P3 is safe for the identity display: its table passes. -/
theorem p3_safe_by_table : Safe (𝟙 injection) p3 :=
  (checkSafe_iff tabP3_tabulates).mp tabP3_accepts

/-- The merge profile is safe for the late display: its table passes. -/
theorem merge_safe_late_by_table : Safe lateDisplay merge :=
  (checkSafe_iff tabMergeLate_tabulates).mp tabMergeLate_accepts

/-- The merge profile is not safe for the identity display: its table fails. -/
theorem merge_not_safe_id_by_table : ¬ Safe (𝟙 merging) merge := by
  rw [← checkSafe_iff tabMergeId_tabulates, tabMergeId_rejects]
  exact Bool.false_ne_true

end MinervaOrder.FutureEvidence.SafeTable

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tab' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tab.arrows' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tab.arrows

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tab.widthAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tab.widthAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tab.memAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tab.memAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tab.dispAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tab.dispAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkEntry' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkEntry

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkValue' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkValue

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkSafe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkSafe

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.WF' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.WF

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.decidableWF' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.decidableWF

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkSafe_eq_true_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkSafe_eq_true_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkValue_eq_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkValue_eq_true_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.Tabulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.Tabulation

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkSafe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkSafe_iff

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.RootArrow' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.RootArrow

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.arrowEnum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.arrowEnum

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.valueEnum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.valueEnum

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.memRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.memRow

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.dispRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.dispRow

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.entry

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulate

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulate_arrows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulate_arrows

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulate_widthAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulate_widthAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulate_memAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulate_memAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulate_dispAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulate_dispAt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.mem_tabulate_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.mem_tabulate_ext

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.entry_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.entry_transport

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabulation

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.wf_tabulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.wf_tabulate

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.checkSafe_tabulate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.checkSafe_tabulate

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.safe_iff_exists_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.safe_iff_exists_table

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.merge_table_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.merge_table_accepts

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.injectionExt' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.injectionExt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP1' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP1

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP2' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP2

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP3' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP3

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.mergingExt' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.mergingExt

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeLate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeLate

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeId' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeId

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP1_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP1_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP2_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP2_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP3_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP3_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeId_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeId_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP1_accepts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP1_accepts

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP2_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP2_rejects

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP3_accepts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP3_accepts

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_accepts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_accepts

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeId_rejects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeId_rejects

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.short_not_wf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.short_not_wf

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.ext_complete_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.ext_complete_of

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.worldIdx' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.worldIdx

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.injectionCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.injectionCode

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.mergingCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.mergingCode

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.q1Tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.q1Tab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.q2Tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.q2Tab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.q3Tab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.q3Tab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.mergeDLateTab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.mergeDLateTab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.mergeDIdTab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.mergeDIdTab

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP1_tabulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP1_tabulates

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP2_tabulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP2_tabulates

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabP3_tabulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabP3_tabulates

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_tabulates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeLate_tabulates

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.tabMergeId_tabulates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.tabMergeId_tabulates

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.p2_not_safe_by_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.p2_not_safe_by_table

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.p3_safe_by_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.p3_safe_by_table

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.merge_safe_late_by_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.merge_safe_late_by_table

/-- info: 'MinervaOrder.FutureEvidence.SafeTable.merge_not_safe_id_by_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SafeTable.merge_not_safe_id_by_table
