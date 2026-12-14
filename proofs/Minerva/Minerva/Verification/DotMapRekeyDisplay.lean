import Minerva.Verification.DotMapRekey
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-! After regrouping everything under one key, the reader asks just whether
that key is present. The observation language specifies the possible
cumulative messages at the cuts the reader can inspect. -/

namespace Minerva.Verification.DotMapRekey.Display

variable {D : Type}

abbrev State (D : Type) := Frame D Unit Unit
abbrev live : Cell Unit Unit := .live ((), ())

/-- The reader sees one bit, even if many writes are present. -/
def Present (s : State D) : Prop := ∃ d, s d = live

def Shows (s q : State D) : Prop := Present (merge s q)

/-- Absence requires every live dot on either side to have been removed
on the opposite side. An unseen dot does not suppress an offer. -/
theorem absent_iff (s q : State D) :
    ¬ Shows s q ↔
      (∀ d, s d = live → q d = .removed) ∧ (∀ d, q d = live → s d = .removed) := by
  unfold Shows Present merge
  rw [not_exists, ← forall_and]
  apply forall_congr'
  intro d
  cases s d <;> cases q d <;> simp [Cell.merge, live]

def empty : State D := fun _ => .unseen

private theorem merge_assoc (a b c : State D) :
    merge (merge a b) c = merge a (merge b c) := by
  funext d
  unfold merge
  cases a d <;> cases b d <;> cases c d <;> rfl

/-- Cumulative messages suffice even if a cut follows several deliveries. -/
theorem prefix_shows (s : State D) (messages : List (State D)) :
    Present (messages.foldl merge s) ↔ Shows s (messages.foldl merge empty) := by
  have combine (a b : State D) :
      messages.foldl merge (merge a b) = merge a (messages.foldl merge b) := by
    induction messages generalizing b with
    | nil => rfl
    | cons m ms ih => rw [List.foldl_cons, merge_assoc, ih, List.foldl_cons]
  have identity : merge s empty = s := by
    funext d
    unfold merge empty
    cases s d <;> rfl
  unfold Shows
  rw [← combine, identity]

/-- The language is common to all starting states. It need not contain
every possible frame. Include the empty frame to inspect the initial cut. -/
def Separates (queries : Set (State D)) : Prop :=
  ∀ a b, (∀ q ∈ queries, Shows a q ↔ Shows b q) → a = b

/-- Cover every other dot. Either leave this one alone or offer it. -/
noncomputable def isolate (d : D) (offer : Bool) : State D := by
  classical
  exact fun e => if e = d then (if offer then live else .unseen) else .removed

theorem shows_isolate (s : State D) (d : D) (offer : Bool) :
    Shows s (isolate d offer) ↔
      (s d).merge (if offer then live else .unseen) = live := by
  constructor
  · rintro ⟨e, visible⟩
    by_cases same : e = d
    · subst e
      simpa [merge, isolate] using visible
    · cases h : s e <;> simp [merge, isolate, same, h, Cell.merge, live] at visible
  · intro h
    exact ⟨d, by simpa [merge, isolate] using h⟩

private theorem recover {a b : State D} (d : D)
    (equal : ∀ offer, Shows a (isolate d offer) ↔ Shows b (isolate d offer)) :
    a d = b d := by
  simp only [shows_isolate] at equal
  have silent := equal false
  have offered := equal true
  cases ha : a d <;> cases hb : b d <;> simp [ha, hb, Cell.merge, live] at silent offered ⊢
  exact Subsingleton.elim _ _

/-- To force one particular test, leave every *other* dot live in both
states. Any unremoved sibling hides the chosen difference. -/
private noncomputable def exceptAt (d : D) (c : Cell Unit Unit) : State D := by
  classical
  exact fun e => if e = d then c else live

private theorem display_except (d : D) (c : Cell Unit Unit) (q : State D) :
    Shows (exceptAt d c) q ↔
      c.merge (q d) = live ∨ ∃ e, e ≠ d ∧ q e ≠ .removed := by
  constructor
  · rintro ⟨e, visible⟩
    by_cases same : e = d
    · subst e
      exact Or.inl (by simpa [merge, exceptAt] using visible)
    · exact Or.inr ⟨e, same, fun removed => by
        simp [merge, exceptAt, same, removed, live, Cell.merge] at visible⟩
  · rintro (here | ⟨e, other, survives⟩)
    · exact ⟨d, by simpa [merge, exceptAt] using here⟩
    · refine ⟨e, ?_⟩
      cases h : q e <;> simp [merge, exceptAt, other, live, Cell.merge, h] at survives ⊢

private theorem forced {d : D} {offer : Bool} {q : State D}
    (diff : ¬ (Shows (exceptAt d (if offer then .removed else live)) q ↔
      Shows (exceptAt d .unseen) q)) :
    q = isolate d offer := by
  rw [display_except, display_except] at diff
  have others : ¬ ∃ e, e ≠ d ∧ q e ≠ .removed := by
    intro other
    exact diff (iff_of_true (Or.inr other) (Or.inr other))
  simp only [others, or_false] at diff
  funext e
  by_cases same : e = d
  · subst e
    cases offer <;> cases h : q d <;> simp [h, Cell.merge, isolate, live] at diff ⊢
  · have removed : q e = .removed := by
      by_contra wrong
      exact others ⟨e, same, wrong⟩
    simp [isolate, same, removed]

/-- A least separating family, not merely a sufficient test suite. No
finiteness or nonemptiness assumption on the dot type is needed. -/
theorem separates_iff (queries : Set (State D)) :
    Separates queries ↔ ∀ d offer, isolate d offer ∈ queries := by
  constructor
  · intro sep d offer
    by_contra missing
    have clash : exceptAt d (if offer then .removed else live) = exceptAt d .unseen := by
      apply sep
      intro q mem
      by_contra diff
      exact missing (forced diff ▸ mem)
    have impossible := congrFun clash d
    cases offer <;> simp [exceptAt, live] at impossible
  · intro contains a b agree
    funext d
    exact recover d fun offer => agree _ (contains d offer)

private theorem isolate_injective :
    Function.Injective (fun p : D × Bool => isolate p.1 p.2) := by
  rintro ⟨d, offer⟩ ⟨e, offer'⟩ equal
  have atDot := congrFun equal d
  by_cases same : d = e
  · subst e
    cases offer <;> cases offer' <;> simp [isolate, live] at atDot ⊢
  · cases offer <;> simp [isolate, same, live] at atDot

/-- Exactly two distinct cumulative frames per dot are necessary and sufficient. -/
theorem minimum_queries (D : Type) [Fintype D] :
    ∃ basis : Finset (State D), Separates (basis : Set (State D)) ∧
      basis.card = 2 * Fintype.card D ∧
      ∀ qs : Finset (State D), Separates (qs : Set (State D)) → basis ⊆ qs := by
  classical
  let basis := Finset.univ.image (fun p : D × Bool => isolate p.1 p.2)
  refine ⟨basis, (separates_iff _).mpr ?_, ?_, ?_⟩
  · intro d offer
    exact Finset.mem_image.mpr ⟨(d, offer), Finset.mem_univ _, rfl⟩
  · unfold basis
    rw [Finset.card_image_of_injective _ isolate_injective, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  · intro qs sep q mem
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp mem
    exact (separates_iff _).mp sep p.1 p.2

def ternary : Cell Unit Unit ≃ Option Bool where
  toFun
    | .unseen => none
    | .removed => some false
    | .live _ => some true
  invFun
    | none => .unseen
    | some false => .removed
    | some true => live
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | _) <;> rfl

/-- No side information is supplied besides the code and the query. -/
theorem code_bound [Fintype D] {Code : Type} [Fintype Code]
    {queries : Set (State D)} (sep : Separates queries)
    (encode : State D → Code) (read : Code → State D → Prop)
    (exactRead : ∀ s, ∀ q ∈ queries, read (encode s) q ↔ Shows s q) :
    3 ^ Fintype.card D ≤ Fintype.card Code := by
  classical
  letI := Fintype.ofEquiv (Option Bool) ternary.symm
  have injective : Function.Injective encode := by
    intro a b same
    apply sep
    intro q mem
    rw [← exactRead a q mem, ← exactRead b q mem, same]
  have bound := Fintype.card_le_of_injective encode injective
  change Fintype.card (D → Cell Unit Unit) ≤ _ at bound
  rw [Fintype.card_fun, Fintype.card_congr ternary, Fintype.card_option, Fintype.card_bool] at bound
  exact bound

theorem bits_bound [Fintype D] {bits : Nat} {queries : Set (State D)} (sep : Separates queries)
    (encode : State D → Fin bits → Bool) (read : (Fin bits → Bool) → State D → Prop)
    (exactRead : ∀ s, ∀ q ∈ queries, read (encode s) q ↔ Shows s q) :
    3 ^ Fintype.card D ≤ 2 ^ bits := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
    code_bound sep encode read exactRead

/-- Even offering each dot in isolation with all siblings removed, plus
inspecting the initial display, can miss a live versus unseen difference. -/
theorem offers_alone_fail :
    ¬ Separates {q : State Bool | q = empty ∨ ∃ d, q = isolate d true} := by
  intro sep
  have missing := (separates_iff _).mp sep false false
  rcases missing with absent | ⟨d, offered⟩
  · have atOther := congrFun absent true
    simp [isolate, empty] at atOther
  · have atFirst := congrFun offered false
    cases d <;> simp [isolate, live] at atFirst

end Minerva.Verification.DotMapRekey.Display

/-- info: 'Minerva.Verification.DotMapRekey.Display.absent_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.absent_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.prefix_shows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.prefix_shows

/-- info: 'Minerva.Verification.DotMapRekey.Display.separates_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.separates_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.minimum_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.minimum_queries

/-- info: 'Minerva.Verification.DotMapRekey.Display.code_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.code_bound

/-- info: 'Minerva.Verification.DotMapRekey.Display.bits_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.bits_bound

/-- info: 'Minerva.Verification.DotMapRekey.Display.offers_alone_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.offers_alone_fail

/-- info: 'Minerva.Verification.DotMapRekey.Display.shows_isolate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.shows_isolate
