import Minerva.Verification.PermittedObservation

/-! Depth and noninterference. A frame can remove one public guard at
a time. It can treat the payload dots however it wants. The guards and
the payload are ordinary dots under the very same key. -/

noncomputable section

namespace Minerva.Verification.DotMapRekey.Display.Permission

open scoped Classical

variable {G D I : Type}

/-- Each known guard starts live. The sensitive part is an arbitrary
assignment of unseen, removed and live dots. -/
def guarded (G : Type) (x : State D) : State (G ⊕ D) :=
  Sum.elim (fun _ => live) x

private def frame (gs : List G) (q : State D) : State (G ⊕ D) :=
  Sum.elim (fun g => if g ∈ gs then .removed else .unseen) q

def send (g : G) (q : State D) : State (G ⊕ D) := frame [g] q

/-- The limit applies independently at each copy. Repeating a guard
or a payload probe is allowed, and still costs a step. -/
def depth (limit : Nat) : Rule (G ⊕ D) I :=
  fun _ h m => h.length < limit ∧ ∃ g q, m = send g q

private theorem few {limit : Nat} {i : I} {h ms : List (State (G ⊕ D))}
    (ok : Legal (depth limit) i h ms) {z q : State (G ⊕ D)} (cut : q ∈ cuts z ms) :
    ∃ s : Finset G, s.card + h.length ≤ limit ∧
      ∀ g ∉ s, q (.inl g) = z (.inl g) := by
  induction ms generalizing h z with
  | nil => simp [cuts] at cut
  | cons m ms ih =>
    obtain ⟨⟨room, g, body, rfl⟩, rest⟩ := ok
    have keep (e : G) (ne : e ≠ g) :
        merge z (send g body) (.inl e) = z (.inl e) := by
      simp only [merge, send, frame, Sum.elim_inl, List.mem_singleton, ne, if_false]
      cases z (.inl e) <;> rfl
    rcases List.mem_cons.mp cut with first | later
    · refine ⟨{g}, by simp; omega, fun e he => ?_⟩
      rw [first, keep e (by simpa using he)]
    · obtain ⟨s, small, old⟩ := ih rest later
      simp only [List.length_cons] at small
      refine ⟨insert g s, ?_, ?_⟩
      · have bound := Finset.card_insert_le g s
        omega
      · intro e he
        rw [Finset.mem_insert, not_or] at he
        rw [old e he.2, keep e he.1]

private theorem hides [Fintype G] {limit : Nat} (short : limit < Fintype.card G)
    {q : State (G ⊕ D)} (seen : Reachable (I := I) (depth limit) q) (x : State D) :
    Shows (guarded G x) q := by
  obtain ⟨i, ms, legal, cut⟩ := seen
  obtain ⟨s, small, old⟩ := few legal cut
  obtain ⟨g, _, survives⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset G).card by
      rw [Finset.card_univ]
      exact lt_of_le_of_lt (by simpa using small) short)
  exact ⟨.inl g, by rw [merge, old g survives]; rfl⟩

private theorem legal_series {limit : Nat} (i : I) (h : List (State (G ⊕ D)))
    (gs : List G) (q : State D) (room : h.length + gs.length ≤ limit) :
    Legal (depth limit) i h (gs.map (fun g => send g q)) := by
  induction gs generalizing h with
  | nil => trivial
  | cons g gs ih =>
    simp only [List.length_cons] at room
    exact ⟨⟨by omega, g, q, rfl⟩, ih _ (by simp only [List.length_cons]; omega)⟩

private theorem arrives (gs : List G) (nonempty : gs ≠ []) (ps : List G) (b q : State D)
    (stable : merge b q = q) :
    frame (ps ++ gs) q ∈ cuts (frame ps b) (gs.map (fun g => send g q)) := by
  induction gs generalizing ps b with
  | nil => contradiction
  | cons g gs ih =>
    have step : merge (frame ps b) (send g q) = frame (ps ++ [g]) q := by
      funext d
      cases d with
      | inl e =>
        simp only [merge, send, frame, Sum.elim_inl, List.mem_append, List.mem_singleton]
        by_cases mem : e ∈ ps <;> by_cases eq : e = g <;>
          simp only [mem, true_or, false_or, if_false, if_true] <;> simp [eq] <;> rfl
      | inr d => exact congrFun stable d
    rw [List.map_cons, cuts, step]
    by_cases done : gs = []
    · subst gs
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have fixed : merge q q = q := by
        funext d
        unfold merge
        cases q d <;> rfl
      simpa only [List.append_assoc, List.singleton_append] using ih done (ps ++ [g]) q fixed

/-- Once the budget reaches the number of guards, *every* cumulative
payload query is available from that copy. -/
theorem realize [Fintype G] [Nonempty G] {limit : Nat}
    (enough : Fintype.card G ≤ limit) (i : I) (q : State D) :
    ∃ r : State (G ⊕ D), Reachable (I := I) (depth limit) r ∧
      ∀ x : State D, Shows (guarded G x) r ↔ Shows x q := by
  let gs := (Finset.univ : Finset G).toList
  have length : gs.length = Fintype.card G := by simp [gs]
  have pos : 0 < gs.length := length.symm ▸ Fintype.card_pos
  have start : frame ([] : List G) (empty : State D) = empty := by
    funext d
    cases d <;> simp [frame, empty]
  have stable : merge empty q = q := rfl
  have seen := arrives gs (List.ne_nil_of_length_pos pos) [] empty q stable
  rw [List.nil_append, start] at seen
  refine ⟨frame gs q, ⟨i, _, legal_series i [] gs q (by simpa [length] using enough), seen⟩,
    fun x => ?_⟩
  constructor
  · rintro ⟨g | d, hit⟩
    · simp [gs, merge, frame, guarded, Cell.merge, live] at hit
    · exact ⟨d, hit⟩
  · rintro ⟨d, hit⟩
    exact ⟨.inr d, hit⟩

/-- Below the threshold, even an adaptive tree with arbitrarily many
copies has identical replies and guesses on *all* payloads. At and
above it, matching all permitted plans requires equality of payloads. -/
theorem depth_iff (G I : Type) [Fintype G] [Nonempty G] [Nonempty I]
    (limit : Nat) (a b : State D) :
    (∀ p : Plan (G ⊕ D) I, Permitted (depth limit) p (fun _ => []) →
      p.run (fun _ => guarded G a) = p.run (fun _ => guarded G b)) ↔
    limit < Fintype.card G ∨ a = b := by
  rw [indistinguishable_iff]
  constructor
  · intro agree
    by_cases short : limit < Fintype.card G
    · exact Or.inl short
    right
    have sep : Separates (Set.univ : Set (State D)) :=
      (separates_iff _).mpr (fun _ _ => Set.mem_univ _)
    apply sep a b
    intro q _
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨r, seen, reads⟩ := realize (le_of_not_gt short) i q
    rw [← reads, ← reads, agree r seen]
  · rintro (short | rfl) q seen
    · exact iff_of_true (hides short seen a) (hides short seen b)
    · rfl

/-- The protected pairs differ only in their payloads. -/
def Alternatives (G D : Type) (a b : State (G ⊕ D)) : Prop :=
  ∃ x y, a = guarded G x ∧ b = guarded G y

def static (S : Set (State D)) : Rule D I := fun _ _ m => m ∈ S

private theorem untouched {g e : G} (ne : e ≠ g) {q : State D} {i : I}
    {h ms : List (State (G ⊕ D))} (ok : Legal (static {send g q}) i h ms)
    {z r : State (G ⊕ D)} (cut : r ∈ cuts z ms) : r (.inl e) = z (.inl e) := by
  induction ms generalizing h z with
  | nil => simp [cuts] at cut
  | cons m ms ih =>
    obtain ⟨(rfl : m = send g q), tail⟩ := ok
    have keep : merge z (send g q) (.inl e) = z (.inl e) := by
      simp only [merge, send, frame, Sum.elim_inl, List.mem_singleton, ne, if_false]
      cases z (.inl e) <;> rfl
    rcases List.mem_cons.mp cut with first | later
    · exact first.symm ▸ keep
    · exact (ih tail later).trans keep

/-- Every single frame passes even the test that permits unlimited
repetitions on any number of copies. -/
theorem singleton_safe [Nontrivial G] (g : G) (q : State D) :
    Safe (I := I) (static {send g q}) (Alternatives G D) := by
  rintro _ _ ⟨x, y, rfl, rfl⟩
  obtain ⟨e, ne⟩ := exists_ne g
  apply (indistinguishable_iff ..).mpr
  rintro r ⟨_, _, ok, cut⟩
  have visible (z : State D) : Shows (guarded G z) r :=
    ⟨.inl e, by rw [merge, untouched ne ok cut]; rfl⟩
  exact iff_of_true (visible x) (visible y)

private theorem contained {S : Set (State (G ⊕ D))} (all : ∀ g q, send g q ∈ S)
    {limit : Nat} {i : I} {h ms : List (State (G ⊕ D))}
    (legal : Legal (depth limit) i h ms) : Legal (static S) i h ms := by
  induction ms generalizing h with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨⟨_, g, q, rfl⟩, tail⟩ := legal
    exact ⟨all g q, ih tail⟩

/-- There is no greatest safe whitelist. Even the union of the safe
one-frame languages would admit all payload distinctions. -/
theorem no_greatest_static (G D I : Type) [Fintype G] [Nontrivial G] [Nonempty D] [Nonempty I] :
    ¬ ∃ S, Safe (I := I) (static S) (Alternatives G D) ∧
      ∀ T, Safe (I := I) (static T) (Alternatives G D) → T ⊆ S := by
  rintro ⟨S, safe, biggest⟩
  have all (g : G) (q : State D) : send g q ∈ S := biggest _ (singleton_safe g q) rfl
  let full : State D := fun _ => live
  have pair : Alternatives G D (guarded G empty) (guarded G full) :=
    ⟨empty, full, rfl, rfl⟩
  have equal : (empty : State D) = full := by
    apply Or.resolve_left _ (lt_irrefl (Fintype.card G))
    apply (depth_iff G I _ _ _).mp
    apply (indistinguishable_iff ..).mpr
    rintro r ⟨i, ms, legal, cut⟩
    exact (indistinguishable_iff ..).mp (safe _ _ pair) r ⟨i, ms, contained all legal, cut⟩
  obtain ⟨d⟩ := ‹Nonempty D›
  have clash := congrFun equal d
  contradiction

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.realize

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.depth_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.depth_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.singleton_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.singleton_safe

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.no_greatest_static' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.no_greatest_static
