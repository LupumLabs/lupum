import Minerva.Transition.LinkTariffLimits
import Minerva.Transition.LinkTariffRuns

set_option autoImplicit false
namespace Minerva.Transition.LinkTariffExamples
open Minerva.Transition.LinkTariffEnvelope
open Minerva.Transition.LinkTariffLimits
open Minerva.Transition.TypedExitTesting
open Minerva.Transition.PairedRowSpend

def oldFee (s r : Bool) : Nat := if r then 10 else if s then 2 else 1
def control (s : Bool) : Profile Bool := ⟨none, fun r => some (oldFee s r)⟩

theorem control_envelope (s : Bool) (p : Vector Bool) :
    envelope (control s) p = some (max (oldFee s false + p false) (10 + p true)) := by
  have hh : height (control s) p = max (oldFee s false + p false) (10 + p true) + 1 := by
    simp [height, control, rank, Fintype.univ_bool, term, oldFee]
    omega
  simp [envelope, hh, unrank]

theorem control_box (u : Vector Bool) :
    Preserves (control false) (control true) (Product (zero Bool) u) ↔ u false ≤ 8 := by
  rw [greatest_ceiling _ _ 10 (by decide) (by decide) u]
  constructor
  · intro h; exact h false
  · intro h r; cases r
    · exact h
    · trivial

def diagonal (p : Vector Bool) : Prop := p false = p true

theorem diagonal_safe : Preserves (control false) (control true) diagonal := by
  intro p hp
  change p false = p true at hp
  simp [control_envelope, oldFee, hp]

theorem all_max_masks (n : Nat) :
    envelope (control false) (fun _ => n) = some (10+n) ∧
    envelope (control true) (fun _ => n) = some (10+n) := by simp [control_envelope, oldFee]

theorem one_extra_probe_fails :
    Preserves (control false) (control true) diagonal ∧
    ¬ Preserves (control false) (control true)
      (fun p => diagonal p ∨ p = probe (zero Bool) false 9) := by
  refine ⟨diagonal_safe, fun h => ?_⟩
  have bad := h _ (Or.inr rfl)
  change some 10 = some 11 at bad
  contradiction

/-- In a total zero-fee table, a source row and a continuing row can each
supply the common zero maximum. Their distinct reply supports remain visible. -/
theorem absent_vs_present_zero :
    let x : Profile Unit := ⟨some 0, fun _ => none⟩
    let y : Profile Unit := ⟨none, fun _ => some 0⟩
    envelope x (zero Unit) = some 0 ∧ envelope y (zero Unit) = some 0 ∧
    x.reply () ≠ y.reply () ∧ envelope x (fun _ => 1) = some 0 ∧
    envelope y (fun _ => 1) = some 1 := by decide

/-- No per-terminal equality is required when a compulsory continuation
dominates it globally across every nonnegative surcharge. -/
theorem hidden_terminal (p : Vector Unit) :
    envelope (⟨none, fun _ => some 10⟩ : Profile Unit) p =
      envelope (⟨some 7, fun _ => some 10⟩ : Profile Unit) p := by
  apply (envelope_eq_iff ..).2
  simp [height, rank, term]
  omega

/-- A suffix retires one link occurrence per phase, whether used or skipped.
Repeated labels specify distinct occurrences. -/
inductive Link where | first | second | probe9
deriving DecidableEq, Repr

def Link.fee : Link → Nat | .first | .second => 8 | .probe9 => 9

inductive View where | root | suffix (remaining : List Link)
deriving DecidableEq

def command : View → Type
  | .root => Unit
  | .suffix [] => Empty
  | .suffix (_ :: _) => Bool

def next (links : List Link) : View → View
  | .root => .suffix links
  | .suffix [] => .suffix []
  | .suffix (_ :: rest) => .suffix rest

def allowed : View → Bool → Prop
  | .root, _ => True
  | .suffix _, r => r = false

def model (links : List Link) : Interface where
  View := View
  State _ := Bool
  Command := command
  Response _ := Bool
  next {view} {_} _ := next links view
  Terminal := Empty
  row {view} _ _ o := match o with
    | .inr _ => False
    | .inl ⟨r,t⟩ => t = false ∧ allowed view r
  total := by
    intro v s a
    refine ⟨.inl ⟨false,false⟩, rfl, ?_⟩
    cases v <;> trivial

def useFee (use : Bool) (link : Link) : Nat := if use then link.fee else 0

def fee (s : Bool) : (v : View) → command v → Bool → Nat
  | .root, _, r => oldFee s r
  | .suffix [], a, _ => nomatch a
  | .suffix (link :: _), a, _ => useFee a link

def prices (links : List Link) : Pricing (model links) where
  priced {v} s a o k := match o with
    | .inr _ => False
    | .inl ⟨r,t⟩ => (t = false ∧ allowed v r) ∧ k = fee s v a r
  project _ _ o := by
    cases o with
    | inr e => exact e.elim
    | inl pair => exact ⟨fun h => ⟨_, h,rfl⟩, fun ⟨_,h,_⟩ => h⟩

/-- The unique public outcome and cost of any legal suffix tree, including
early halts. Depth is independent of the number of remaining links. -/
def suffixValue {links : List Link} : {d : Nat} → {xs : List Link} →
    Client (model links) d (.suffix xs) → Bool × Nat
  | _, _, .halt b => (b,0)
  | _, [], .act a _ => nomatch a
  | _, link :: _, .act use child =>
    let v := suffixValue (child false)
    (v.1, useFee use link + v.2)

theorem suffix_run_iff {links : List Link} {d : Nat} {xs : List Link}
    (c : Client (model links) d (.suffix xs)) (s : Bool) (e : Ending Empty) (k : Nat) :
    Runs (prices links) c s e k ↔ e = .verdict (suffixValue c).1 ∧ k = (suffixValue c).2 := by
  match d, xs, c with
  | n, rest, .halt b =>
    simp [Runs, suffixValue]
    intro _; rfl
  | _, [], .act a _ => exact nomatch a
  | _, link :: xs, .act use child =>
    constructor
    · rintro (⟨z,_,_⟩ | ⟨r,t,inc,rest,⟨⟨ht,hr⟩,hi⟩,more,hk⟩)
      · exact z.elim
      · change r = false at hr
        subst r; subst t; subst inc; subst k
        obtain ⟨he,hrest⟩ := (suffix_run_iff (child false) false e rest).1 more
        exact ⟨he, congrArg (_ + ·) hrest⟩
    · rintro ⟨he,hk⟩
      exact Or.inr ⟨false,false,_,_,⟨⟨rfl,rfl⟩,rfl⟩,
        (suffix_run_iff (child false) false e _).2 ⟨he,rfl⟩,hk⟩
termination_by d

theorem root_run_iff (links : List Link) {d : Nat}
    (child : Bool → Client (model links) d (.suffix links)) (s : Bool) (e : Ending Empty) (k : Nat) :
    Runs (prices links) (.act () child : Client (model links) (d+1) .root) s e k ↔
      ∃ r, e = .verdict (suffixValue (child r)).1 ∧ k = oldFee s r + (suffixValue (child r)).2 := by
  constructor
  · rintro (⟨z,_,_⟩ | ⟨r,t,inc,j,⟨⟨ht,_⟩,hi⟩,more,rfl⟩)
    · exact z.elim
    · obtain ⟨he,hj⟩ := (suffix_run_iff (child r) t e j).1 more
      exact ⟨r,he,congrArg₂ Nat.add hi hj⟩
  · rintro ⟨r,he,rfl⟩
    exact Or.inr ⟨r,false,_,_,⟨⟨rfl,trivial⟩,rfl⟩,
      (suffix_run_iff (child r) false ..).2 ⟨he,rfl⟩,rfl⟩

def totalFee (xs : List Link) : Nat := (xs.map Link.fee).sum

theorem suffix_bound {links xs : List Link} {d : Nat} (c : Client (model links) d (.suffix xs)) :
    (suffixValue c).2 ≤ totalFee xs := by
  match d, xs, c with
  | _, _, .halt b => simp [suffixValue]
  | _, [], .act a _ => exact nomatch a
  | _, link :: xs, .act use child =>
    have ih := suffix_bound (child false)
    have hu : useFee use link ≤ link.fee := by
      unfold useFee
      split <;> simp
    change useFee use link + _ ≤ link.fee + totalFee xs
    exact Nat.add_le_add hu ih
termination_by d

def Within {links : List Link} {d : Nat} (c : Client (model links) d .root) (s : Bool) (b : Nat) : Prop :=
  ∀ e k, Runs (prices links) c s e k → k ≤ b

def ObservationallyEqual {links : List Link} {d : Nat} (c : Client (model links) d .root) : Prop :=
  (∀ e, c.Ends false e ↔ c.Ends true e) ∧ ∀ b, Within c false b ↔ Within c true b

def rootPeak {links : List Link} {d : Nat} (child : Bool → Client (model links) d (.suffix links))
    (s : Bool) : Nat := max (oldFee s false + (suffixValue (child false)).2)
                            (10 + (suffixValue (child true)).2)

theorem root_peak (links : List Link) {d : Nat} (child : Bool → Client (model links) d (.suffix links))
    (s : Bool) :
    Within (.act () child : Client (model links) (d+1) .root) s (rootPeak child s) ∧
    ∃ e, Runs (prices links) (.act () child : Client (model links) (d+1) .root) s e (rootPeak child s) := by
  constructor
  · intro e k run
    obtain ⟨r,_,rfl⟩ := (root_run_iff links child s e k).1 run
    cases r
    · exact le_max_left ..
    · exact le_max_right (oldFee s false + (suffixValue (child false)).2) _
  · unfold rootPeak
    by_cases h : oldFee s false + (suffixValue (child false)).2 ≤ 10 + (suffixValue (child true)).2
    · rw [max_eq_right h]
      exact ⟨_,(root_run_iff links child s ..).2 ⟨true,rfl,rfl⟩⟩
    · rw [max_eq_left (by omega)]
      exact ⟨_,(root_run_iff links child s ..).2 ⟨false,rfl,rfl⟩⟩

theorem typed_control_iff (links : List Link) {d : Nat} (child : Bool → Client (model links) d (.suffix links)) :
    ObservationallyEqual (.act () child : Client (model links) (d+1) .root) ↔
      envelope (control false) (fun r => (suffixValue (child r)).2) =
      envelope (control true) (fun r => (suffixValue (child r)).2) := by
  simp only [control_envelope, Option.some.injEq]
  change _ ↔ rootPeak child false = rootPeak child true
  have cuts : ∀ s b, Within (.act () child : Client (model links) (d+1) .root) s b ↔ rootPeak child s ≤ b := by
    intro s b
    obtain ⟨le, e, hit⟩ := root_peak links child s
    exact ⟨fun cap => cap e _ hit, fun hb e k run => (le e k run).trans hb⟩
  constructor
  · rintro ⟨_, budgets⟩
    apply le_antisymm
    · exact (cuts ..).1 ((budgets _).2 ((cuts ..).2 le_rfl))
    · exact (cuts ..).1 ((budgets _).1 ((cuts ..).2 le_rfl))
  · intro eq
    constructor
    · intro e
      have ends : ∀ s : Bool, (.act () child : Client (model links) (d+1) .root).Ends s e ↔
          ∃ r, e = .verdict (suffixValue (child r)).1 := by
        intro s
        rw [ends_iff_exists_runs (prices links)]
        constructor
        · rintro ⟨k,run⟩
          obtain ⟨r,he,_⟩ := (root_run_iff links child s e k).1 run
          exact ⟨r,he⟩
        · rintro ⟨r,he⟩
          exact ⟨_,(root_run_iff links child s e _).2 ⟨r,he,rfl⟩⟩
      exact (ends false).trans (ends true).symm
    · intro b
      rw [cuts, cuts, eq]

theorem every_client_safe_of_total_eight (links : List Link) (le : totalFee links ≤ 8) {d : Nat}
    (c : Client (model links) d .root) : ObservationallyEqual c := by
  match d, c with
  | _, .halt b => exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | _, .act () child =>
    apply (typed_control_iff links child).2
    have safe := (control_box (fun _ => 8)).2 le_rfl
    apply safe
    exact fun r => ⟨Nat.zero_le _, (suffix_bound (child r)).trans le⟩

/-- A single realizable cheap-only probe is added to a correlated family on a
concrete one-link interface. All diagonal clients, at every depth, preserve. -/
def oneChoice (link : Link) (use : Bool → Bool) (leaf : Bool → Bool) :
    Bool → Client (model [link]) 1 (.suffix [link]) :=
  fun r => .act (use r) (fun _ => .halt (leaf r))

theorem typed_diagonal (link : Link) {d : Nat}
    (child : Bool → Client (model [link]) d (.suffix [link]))
    (corr : (suffixValue (child false)).2 = (suffixValue (child true)).2) :
    ObservationallyEqual (.act () child : Client (model [link]) (d+1) .root) :=
  (typed_control_iff [link] child).2 (diagonal_safe _ corr)

def bothOnCheap : Bool → Client (model [.first,.second]) 2 (.suffix [.first,.second]) :=
  fun r => .act (!r) (fun _ => .act (!r) (fun _ => .halt true))

theorem typed_nine_one_hot :
    let child := oneChoice .probe9 (!·) (fun _ => true)
    let c : Client (model [.probe9]) 2 .root := .act () child
    rootPeak child false = 10 ∧ rootPeak child true = 11 ∧
    ¬ ObservationallyEqual c ∧ Runs (prices [.probe9]) c false (.verdict true) 10 ∧
      Runs (prices [.probe9]) c true (.verdict true) 11 := by
  dsimp only
  refine ⟨by decide, by decide, fun h => ?_, (root_run_iff ..).2 ⟨false,rfl,by decide⟩,
    (root_run_iff ..).2 ⟨false,rfl,by decide⟩⟩
  have bad := (typed_control_iff _ _).1 h
  change some 10 = some 11 at bad
  contradiction

/-- Quantifies over every finite typed client at either one-link root. The
composition has a legal depth-three separator with attained maxima 17 and 18. -/
theorem individual_links_and_composite :
    (∀ d (c : Client (model [.first]) d .root), ObservationallyEqual c) ∧
    (∀ d (c : Client (model [.second]) d .root), ObservationallyEqual c) ∧
    (let c : Client (model [.first,.second]) 3 .root := .act () bothOnCheap
     rootPeak bothOnCheap false = 17 ∧ rootPeak bothOnCheap true = 18 ∧
     Within c false 17 ∧ Runs (prices [.first,.second]) c false (.verdict true) 17 ∧
     Within c true 18 ∧ Runs (prices [.first,.second]) c true (.verdict true) 18 ∧
     ¬ ObservationallyEqual c) := by
  dsimp only
  refine ⟨fun _ c => every_client_safe_of_total_eight _ (by decide) c,
    fun _ c => every_client_safe_of_total_eight _ (by decide) c, by decide, by decide,
    (root_peak _ bothOnCheap false).1, (root_run_iff ..).2 ⟨false,rfl,by decide⟩,
    (root_peak _ bothOnCheap true).1, (root_run_iff ..).2 ⟨false,rfl,by decide⟩, fun h => ?_⟩
  have bad := (typed_control_iff _ _).1 h
  change some 17 = some 18 at bad
  contradiction

/-- Checking every one-coordinate maximum while omitting the all-minimum
vector misses the difference between the two global terminal peaks. -/
theorem dropping_minimum_fails :
    let x : Profile Unit := ⟨some 10, fun _ => some 1⟩
    let y : Profile Unit := ⟨some 11, fun _ => some 1⟩
    (∀ r, envelope x (probe (zero Unit) r 50) = envelope y (probe (zero Unit) r 50)) ∧
    envelope x (zero Unit) = some 10 ∧ envelope y (zero Unit) = some 11 := by decide

/-- This catalogue admits either coordinate alone at any price below its cap,
but disallows paying both positive coordinates together. It has every extreme
probe and is strictly smaller than the independent box when both caps are positive. -/
def axes (u : Vector Bool) (p : Vector Bool) : Prop :=
  Product (zero Bool) u p ∧ (p false = 0 ∨ p true = 0)

theorem axes_frontier (u : Vector Bool) :
    Preserves (control false) (control true) (axes u) ↔ u false ≤ 8 := by
  have iffBox : Preserves (control false) (control true) (axes u) ↔
      Preserves (control false) (control true) (Product (zero Bool) u) := by
    rw [product_extremes (control false) (control true) (zero Bool) u (fun r => Nat.zero_le _)]
    constructor
    · intro h
      refine ⟨h _ ⟨fun _ => ⟨le_rfl, Nat.zero_le _⟩, Or.inl rfl⟩, fun r => ?_⟩
      apply h
      refine ⟨fun t => ?_, ?_⟩
      · by_cases ht : t = r
        · subst t; simp [probe, zero]
        · simp [probe, ht, zero]
      · cases r
        · exact Or.inr rfl
        · exact Or.inl rfl
    · rintro ⟨hz,hp⟩
      intro p h
      exact (product_extremes (control false) (control true) (zero Bool) u (fun r => Nat.zero_le _)).2
        ⟨hz,hp⟩ p h.1
  exact iffBox.trans (control_box u)

theorem axes_strict : ¬ axes (fun _ => 8) (fun _ => 8) ∧
    Product (zero Bool) (fun _ => 8) (fun _ => 8) := by simp [axes, Product, zero]

theorem typed_all_max_masks :
    let child := oneChoice .probe9 (fun _ => true) (fun _ => true)
    let c : Client (model [.probe9]) 2 .root := .act () child
    rootPeak child false = 19 ∧ rootPeak child true = 19 ∧ ObservationallyEqual c := by
  exact ⟨by decide, by decide, typed_diagonal .probe9 _ rfl⟩

private abbrev MixedOutcome := (Σ _ : Unit, Bool) ⊕ Bool

private inductive MixedCommand where
  | enter
  | finish

private def mixedRow (s : Bool) (a : MixedCommand) (o : MixedOutcome) : Prop :=
  o = .inl ⟨(), s⟩ ∨ (a = .enter ∧ o = .inr true)

private abbrev mixed : Interface where
  View := Unit
  State _ := Bool
  Command _ := MixedCommand
  Response _ := Unit
  next _ := ()
  Terminal := Bool
  row := mixedRow
  total s _ := ⟨.inl ⟨(), s⟩, Or.inl rfl⟩

private def returnFee (s : Bool) : Nat := if s then 4 else 3

private def mixedFee (s : Bool) (a : MixedCommand) (o : MixedOutcome) : Nat :=
  match a with
  | .finish => 5
  | .enter =>
    match o with
    | .inl _ => returnFee s
    | .inr _ => 10

private def mixedPrice : Pricing mixed where
  priced s a o k := mixedRow s a o ∧ k = mixedFee s a o
  project _ _ _ := ⟨fun row => ⟨_, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

private def mixedSuffix : Unit → Client mixed 1 () := fun _ =>
  .act .finish fun _ => .halt false

private def mixedClient : Client mixed 2 () := .act .enter mixedSuffix

private def mixedProfile (s : Bool) : Profile Unit :=
  ⟨some 10, fun _ => some (returnFee s)⟩

private theorem mixedPeaks (s : Bool) :
    LinkTariffRuns.RowPeaks (v := ()) mixedPrice s .enter (mixedProfile s) := by
  constructor
  · constructor
    · intro k hit
      obtain rfl : 10 = k := Option.some.inj hit
      exact ⟨true, Or.inr ⟨rfl, rfl⟩, rfl⟩
    · rintro k ⟨reason, _, eq⟩
      exact ⟨10, rfl, Nat.le_of_eq eq⟩
  · intro r
    cases r
    constructor
    · intro k hit
      obtain rfl : returnFee s = k := Option.some.inj hit
      exact ⟨s, Or.inl rfl, rfl⟩
    · rintro k ⟨t, _, eq⟩
      exact ⟨returnFee s, rfl, Nat.le_of_eq eq⟩

private theorem mixedFixed (s : Bool) :
    LinkTariffRuns.FixedSuffix (v := ()) mixedPrice s .enter mixedSuffix (fun _ => 5) (fun _ => false) := by
  intro r t _ _ e k
  simp [mixedSuffix, Runs, mixedPrice, mixedRow, mixedFee, and_comm]

private theorem mixedSupport : LinkTariffRuns.SameSupport (v := ()) mixedPrice false .enter true := by
  constructor
  · intro z
    simp [mixedPrice, mixedRow, mixedFee]
  · intro r
    cases r
    exact ⟨fun _ => ⟨true, returnFee true, Or.inl rfl, rfl⟩,
      fun _ => ⟨false, returnFee false, Or.inl rfl, rfl⟩⟩

/-- The source row fixes the common spend threshold despite unequal reply fees. -/
theorem mixed_source_observations :
    (∀ e : Ending Bool, mixedClient.Ends true e ↔ e = .source true ∨ e = .verdict false) ∧
    Runs mixedPrice mixedClient true (.source true) 10 ∧
    Runs mixedPrice mixedClient true (.verdict false) 9 ∧
    ∀ b, (∀ e k, Runs mixedPrice mixedClient true e k → k ≤ b) ↔ 10 ≤ b := by
  let tariff : Vector Unit := fun _ => 5
  have agreed := (LinkTariffRuns.actual_observations_iff_envelope (v := ()) mixedPrice false .enter
    mixedSuffix tariff (fun _ => false) true (mixedProfile false) (mixedProfile true)
    (mixedPeaks false) (mixedPeaks true) (mixedFixed false) (mixedFixed true) mixedSupport).2 (by decide)
  have leftEnds (e : Ending Bool) :
      mixedClient.Ends false e ↔ e = .source true ∨ e = .verdict false := by
    change (.act .enter mixedSuffix : Client mixed 2 ()).Ends false e ↔ _
    rw [LinkTariffRuns.actual_ends_iff (v := ()) mixedPrice false .enter mixedSuffix tariff _ (mixedFixed false)]
    simp [mixedPrice, mixedRow, mixedFee, and_comm]
  have peak := LinkTariffRuns.envelope_actual_peak (v := ()) mixedPrice false .enter mixedSuffix tariff
    (fun _ => false) _ (mixedPeaks false) (mixedFixed false)
  have attained : envelope (mixedProfile false) tariff = some 10 := by decide
  have leftCap (b : Nat) : (∀ e k, Runs mixedPrice mixedClient false e k → k ≤ b) ↔ 10 ≤ b := by
    constructor
    · intro within
      obtain ⟨e, run⟩ := peak.1 10 attained
      exact within e 10 run
    · intro within e k run
      obtain ⟨j, hit, le⟩ := peak.2 k ⟨e, run⟩
      obtain rfl : 10 = j := Option.some.inj (attained.symm.trans hit)
      exact le.trans within
  refine ⟨fun e => (agreed.1 e).symm.trans (leftEnds e), ?_, ?_,
    fun b => (agreed.2 b).symm.trans (leftCap b)⟩
  · exact (LinkTariffRuns.actual_runs_iff (v := ()) mixedPrice true .enter mixedSuffix tariff _ (mixedFixed true) ..).2
      (Or.inl ⟨true, ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩, rfl⟩)
  · exact (LinkTariffRuns.actual_runs_iff (v := ()) mixedPrice true .enter mixedSuffix tariff _ (mixedFixed true) ..).2
      (Or.inr ⟨(), true, 4, ⟨Or.inl rfl, rfl⟩, rfl, rfl⟩)

end Minerva.Transition.LinkTariffExamples

open Minerva.Transition.LinkTariffEnvelope Minerva.Transition.LinkTariffLimits Minerva.Transition.LinkTariffExamples

#guard rank none = 0
#guard rank (some 0) = 1
#guard ceiling (some 1) (some 2) 10 (by decide) (by decide) = Ceiling.finite 8
#guard ceiling (some 10) (some 10) 10 (by decide) (by decide) = Ceiling.unlimited
-- The larger coefficient fits at ten and rules out a baseline of nine.
#guard ceiling (some 10) (some 1) 10 (by decide) (by decide) = Ceiling.finite 0
#guard term (some 10) 0 > 9 + 1
#guard envelope (control false) (probe (zero Bool) false 8) = some 10
#guard envelope (control true) (probe (zero Bool) false 8) = some 10
#guard envelope (control false) (probe (zero Bool) false 9) = some 10
#guard envelope (control true) (probe (zero Bool) false 9) = some 11
#guard rootPeak (oneChoice .probe9 (fun _ => true) (fun _ => true)) false = 19
#guard rootPeak (oneChoice .probe9 (fun _ => true) (fun _ => true)) true = 19
#guard rootPeak bothOnCheap false = 17
#guard rootPeak bothOnCheap true = 18

#guard extremeCheck (control false) (control true) (zero Bool) (fun _ => 8)
#guard !(extremeCheck (control false) (control true) (zero Bool) (fun _ => 9))

/-- info: 'Minerva.Transition.LinkTariffExamples.control_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.control_envelope

/-- info: 'Minerva.Transition.LinkTariffExamples.control_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.control_box

/-- info: 'Minerva.Transition.LinkTariffExamples.diagonal_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.diagonal_safe

/-- info: 'Minerva.Transition.LinkTariffExamples.all_max_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.all_max_masks

/-- info: 'Minerva.Transition.LinkTariffExamples.one_extra_probe_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.one_extra_probe_fails

/-- info: 'Minerva.Transition.LinkTariffExamples.absent_vs_present_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.absent_vs_present_zero

/-- info: 'Minerva.Transition.LinkTariffExamples.hidden_terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.hidden_terminal

/-- info: 'Minerva.Transition.LinkTariffExamples.suffix_run_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.suffix_run_iff

/-- info: 'Minerva.Transition.LinkTariffExamples.root_run_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.root_run_iff

/-- info: 'Minerva.Transition.LinkTariffExamples.suffix_bound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.suffix_bound

/-- info: 'Minerva.Transition.LinkTariffExamples.root_peak' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.root_peak

/-- info: 'Minerva.Transition.LinkTariffExamples.typed_control_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.typed_control_iff

/-- info: 'Minerva.Transition.LinkTariffExamples.every_client_safe_of_total_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.every_client_safe_of_total_eight

/-- info: 'Minerva.Transition.LinkTariffExamples.typed_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.typed_diagonal

/-- info: 'Minerva.Transition.LinkTariffExamples.typed_nine_one_hot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.typed_nine_one_hot

/-- info: 'Minerva.Transition.LinkTariffExamples.individual_links_and_composite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.individual_links_and_composite

/-- info: 'Minerva.Transition.LinkTariffExamples.dropping_minimum_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.dropping_minimum_fails

/-- info: 'Minerva.Transition.LinkTariffExamples.axes_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.axes_frontier

/-- info: 'Minerva.Transition.LinkTariffExamples.axes_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.axes_strict

/-- info: 'Minerva.Transition.LinkTariffExamples.typed_all_max_masks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.typed_all_max_masks

/-- info: 'Minerva.Transition.LinkTariffExamples.mixed_source_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.mixed_source_observations

/-- info: 'Minerva.Transition.LinkTariffExamples.model' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.model

/-- info: 'Minerva.Transition.LinkTariffExamples.prices' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkTariffExamples.prices
