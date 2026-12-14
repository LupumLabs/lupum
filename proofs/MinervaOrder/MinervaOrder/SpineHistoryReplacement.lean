import MinervaOrder.SpineHistoryPassage
import MinervaOrder.SpineReplacement

/-!
# Replacement with archived sender observations

The sender's terminal result pairs the receiver input with the declared archive
view. That view remains observable while receiver states and labels stay in
the actual input's family. Choosing the full sender history as the view also
preserves its ledger; an arbitrary projection need not do so.
-/

namespace MinervaOrder.Spine.HistoryPassage

variable {S S' A O H P Q V : Type*} {R R' : O → Type*} {B : O → Type*}

def input (up : Observation S P (O × H)) (s : S) : O := (up.result s).1

inductive ArchivedRelated (RA : S → S' → Prop) (RB : ∀ o, R o → R' o → Prop) :
    Passage.State S S (Σ o, R o) → Passage.State S' S' (Σ o, R' o) → Prop
  | upstream {s t} (sender : RA s t) : ArchivedRelated RA RB (.upstream s) (.upstream t)
  | downstream {s t o r r'} (sender : RA s t) (receiver : RB o r r') :
      ArchivedRelated RA RB (.downstream s ⟨o, r⟩) (.downstream t ⟨o, r'⟩)

private theorem ArchivedRelated.reverse {RA : S → S' → Prop} {RB : ∀ o, R o → R' o → Prop}
    {p q} (h : ArchivedRelated RA RB p q) :
    ArchivedRelated (fun t s => RA s t) (fun o r' r => RB o r r') q p := by
  cases h with
  | upstream h => exact .upstream h
  | downstream hA hB => exact .downstream hA hB

def retainedObservation (T : LTS S A) (up : Observation S P (O × H))
    (down : ∀ o, Observation (R o) Q V) :
    Observation (State T (input up) R) (P ⊕ (O × H × Q)) (Option (O × H × V)) where
  state q := match q.1 with
    | .upstream s => .inl (up.state s)
    | .downstream s r => .inr (r.1, (up.result s).2, (down r.1).state r.2)
  result q := match q.1 with
    | .upstream _ => none
    | .downstream s r => some (r.1, (up.result s).2, (down r.1).result r.2)

variable {T : LTS S A} {T' : LTS S' A} {U : ∀ o, LTS (R o) (B o)}
  {U' : ∀ o, LTS (R' o) (B o)} {up : Observation S P (O × H)}
  {up' : Observation S' P (O × H)} {down : ∀ o, Observation (R o) Q V}
  {down' : ∀ o, Observation (R' o) Q V} {receive : ∀ o, R o} {receive' : ∀ o, R' o}
  {RA : S → S' → Prop} {RB : ∀ o, R o → R' o → Prop}

private theorem replacement_simulation
    (hA : StrongReplacement T T' up up' RA)
    (hB : ∀ o, Simulation (U o) (U' o) (RB o))
    (handoff : ∀ s t, RA s t → T.Terminal s →
      RB (input up s) (receive (input up s)) (receive' (input up s))) :
    Simulation (system T U (input up) receive) (system T' U' (input up') receive')
      (fun p q => ArchivedRelated RA RB p.1 q.1) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩ hr a ⟨p', hp'⟩ hs
  cases hr with
  | upstream hr =>
    cases hs with
    | upstream hs =>
      obtain ⟨t', ht, hr'⟩ := hA.bisimulation.1 hr hs
      exact ⟨upstream t', .upstream ht, .upstream hr'⟩
    | handoff hs =>
      have ht := (hA.bisimulation.terminal_iff hr).mp hs
      have hi : input up _ = input up' _ := congrArg Prod.fst (hA.result_eq _ _ hr hs)
      refine ⟨downstream _ ht (receive' _), .handoff ht, ?_⟩
      change ArchivedRelated RA RB (.downstream _ ⟨input up _, receive _⟩)
        (.downstream _ ⟨input up' _, receive' _⟩)
      rw [← hi]
      exact .downstream hr (handoff _ _ hr hs)
  | downstream hsender hreceiver =>
    cases hs with
    | downstream hs =>
      cases hs with
      | step hs =>
        obtain ⟨r', hr', hrel⟩ := hB _ hreceiver hs
        exact ⟨⟨.downstream _ ⟨_, r'⟩, hq⟩, .downstream (.step hr'),
          .downstream hsender hrel⟩

theorem replacement
    (hA : StrongReplacement T T' up up' RA)
    (hB : ∀ o, StrongReplacement (U o) (U' o) (down o) (down' o) (RB o))
    (handoff : ∀ s t, RA s t → T.Terminal s →
      RB (input up s) (receive (input up s)) (receive' (input up s))) :
    StrongReplacement (system T U (input up) receive) (system T' U' (input up') receive')
      (retainedObservation T up down) (retainedObservation T' up' down')
      (fun p q => ArchivedRelated RA RB p.1 q.1) := by
  refine ⟨⟨replacement_simulation hA (fun o => (hB o).bisimulation.1) handoff, ?_⟩, ?_, ?_⟩
  · have reverse := replacement_simulation hA.flip (fun o => (hB o).bisimulation.2)
      (receive := receive') (receive' := receive) (fun t s hr ht => by
        have hs := (hA.bisimulation.terminal_iff hr).mpr ht
        have hi : input up' t = input up s := congrArg Prod.fst (hA.result_eq _ _ hr hs).symm
        rw [hi]
        exact handoff s t hr hs)
    intro q p hr a q' hq
    obtain ⟨p', hp, hr'⟩ := reverse hr.reverse hq
    exact ⟨p', hp, hr'.reverse⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hr
    cases hr with
    | upstream hr => exact congrArg Sum.inl (hA.state_eq _ _ hr)
    | downstream hsender hreceiver =>
      have ha := congrArg Prod.snd (hA.result_eq _ _ hsender hp.1)
      have hb := (hB _).state_eq _ _ hreceiver
      change Sum.inr (_, _, _) = Sum.inr (_, _, _)
      rw [ha, hb]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hr ht
    cases hr with
    | upstream hr => exact False.elim (upstream_not_terminal _ ht)
    | downstream hsender hreceiver =>
      have ha := congrArg Prod.snd (hA.result_eq _ _ hsender hp.1)
      have hraw := (projection.terminal_iff rfl).mp ht
      have hfamily := (fiber_terminal_iff _ _).mp ((Passage.downstream_terminal_iff _ _).mp hraw)
      have hb := (hB _).result_eq _ _ hreceiver hfamily
      change some (_, _, _) = some (_, _, _)
      rw [ha, hb]

theorem retained_archive_eq
    {related : State T (input up) R → State T' (input up') R' → Prop}
    (h : StrongReplacement
    (system T U (input up) receive) (system T' U' (input up') receive')
    (retainedObservation T up down) (retainedObservation T' up' down') related)
    {s : S} {t : S'} (hs : T.Terminal s) (ht : T'.Terminal t)
    {r : R (input up s)} {r' : R' (input up' t)}
    (hr : related (downstream s hs r) (downstream t ht r')) :
    (up.result s).2 = (up'.result t).2 := by
  have heq := h.state_eq (downstream s hs r) (downstream t ht r') hr
  have hpair := Sum.inr.inj heq
  exact congrArg (fun v => v.2.1) hpair

end MinervaOrder.Spine.HistoryPassage

/-- info: 'MinervaOrder.Spine.HistoryPassage.replacement' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.replacement

/-- info: 'MinervaOrder.Spine.HistoryPassage.retained_archive_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.HistoryPassage.retained_archive_eq
