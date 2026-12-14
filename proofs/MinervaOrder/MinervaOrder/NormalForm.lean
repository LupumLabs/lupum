import MinervaOrder.Completion

/-!
# Normal-form label certificates

Fixed-state identity and action invariance bind a label to every observed
terminal execution. A potential supplies termination. Monotonicity of the
validated label supplies the stronger least-closure contract.
-/

namespace MinervaOrder.FairClosure.NormalForm

variable {ι α : Type*} {U : ι → α → α} {label : α → α}

/-- Both obligations quantify over the exact action family and full carrier. -/
structure Certificate (U : ι → α → α) (label : α → α) : Prop where
  fixed : ∀ s, CommonFixed U s → label s = s
  action : ∀ i s, label (U i s) = label s

theorem Certificate.word_invariant (cert : Certificate U label) (w : List ι) (s : α) :
    label (stepWord U w s) = label s := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => rw [stepWord_cons, ih, cert.action]

theorem Certificate.reachable_invariant (cert : Certificate U label) {s t : α}
    (ht : Reachable U s t) : label t = label s := by
  obtain ⟨w, rfl⟩ := ht
  exact cert.word_invariant w s

/-- An observed terminal path needs no termination or fairness premise. -/
theorem Certificate.terminal_eq (cert : Certificate U label) {s t : α}
    (ht : Reachable U s t) (hfixed : CommonFixed U t) : t = label s :=
  (cert.fixed t hfixed).symm.trans (cert.reachable_invariant ht)

theorem Certificate.fair_stabilizes (cert : Certificate U label) {s : α}
    {μ : α → ℕ} {M : ℕ} (hpot : IsPotential U s μ M)
    {σ : ℕ → ι} (hfair : Fair σ) : Stabilizes U s σ (label s) := by
  obtain ⟨t, ht, hst⟩ := hpot.fair_stabilizes hfair
  have heq := cert.terminal_eq
    ((reduces_of_stabilizes hst).reachable (Reachable.refl U s)) ht
  rwa [heq] at hst

theorem Certificate.determinate (cert : Certificate U label) {s : α}
    {μ : α → ℕ} {M : ℕ} (hpot : IsPotential U s μ M) : Determinate U s :=
  ⟨label s, fun _ hfair => cert.fair_stabilizes hpot hfair⟩

/-- Empty action families have the identity label and an empty terminal path. -/
theorem Certificate.terminal [Fintype ι] (cert : Certificate U label) {s : α}
    {μ : α → ℕ} {M : ℕ} (hpot : IsPotential U s μ M) :
    Reachable U s (label s) ∧ CommonFixed U (label s) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have hf : CommonFixed U s := fun i => isEmptyElim i
    rw [cert.fixed s hf]
    exact ⟨Reachable.refl U s, hf⟩
  | inr hnonempty =>
    obtain ⟨σ, hσ⟩ := exists_fair (ι := ι)
    have hs := cert.fair_stabilizes hpot hσ
    exact ⟨(reduces_of_stabilizes hs).reachable (Reachable.refl U s),
      commonFixed_of_stabilizes hσ hs⟩

section Finite

variable [PartialOrder α] [Finite α] [Fintype ι]

theorem Certificate.reachable (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (s : α) : Reachable U s (label s) :=
  (cert.terminal (isPotential_of_finite fun x _ i => hinfl i x)).1

theorem Certificate.commonFixed (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (s : α) : CommonFixed U (label s) :=
  (cert.terminal (isPotential_of_finite fun x _ i => hinfl i x)).2

theorem Certificate.reduces (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (s : α) : Reduces U s (label s) := by
  obtain ⟨w, hw⟩ := cert.reachable hinfl s
  rw [← hw]
  exact reduces_stepWord U w s

theorem Certificate.confluent (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) : ConfluentOn U (fun _ => True) := by
  intro s _ t v ht hv
  have htl := cert.reachable_invariant (ht.reachable (Reachable.refl U s))
  have hvl := cert.reachable_invariant (hv.reachable (Reachable.refl U s))
  refine ⟨label s, ?_, ?_⟩
  · simpa only [htl] using cert.reduces hinfl t
  · simpa only [hvl] using cert.reduces hinfl v

theorem Certificate.inflationary (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (s : α) : s ≤ label s := by
  obtain ⟨w, hw⟩ := cert.reachable hinfl s
  rw [← hw]
  exact InflationaryOn.le_stepWord (fun x _ i => hinfl i x) (Reachable.refl U s) w

theorem Certificate.leastCommonFixed (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (hmono : Monotone label) (s : α) :
    LeastCommonFixed U s (label s) :=
  ⟨cert.commonFixed hinfl s, cert.inflationary hinfl s,
    fun z hsz hz => (hmono hsz).trans_eq (cert.fixed z hz)⟩

/-- The supplied label is retained; no endpoint selection is performed. -/
def Certificate.completion (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (hmono : Monotone label) : Completion U where
  endpoint := label
  least := cert.leastCommonFixed hinfl hmono

theorem Certificate.barrier (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (hmono : Monotone label) : Barrier U := by
  intro x z hx hz i
  calc
    U i x ≤ label (U i x) := cert.inflationary hinfl _
    _ = label x := cert.action i x
    _ ≤ label z := hmono hx
    _ = z := cert.fixed z hz

theorem Certificate.leastClosure (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) (hmono : Monotone label) (s : α) : LeastClosure U s :=
  ⟨label s, cert.leastCommonFixed hinfl hmono s,
    fun _ hfair => cert.fair_stabilizes (isPotential_of_finite fun x _ i => hinfl i x) hfair⟩

theorem Certificate.monotone_iff_barrier (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) : Monotone label ↔ Barrier U := by
  refine ⟨cert.barrier hinfl, fun hb => ?_⟩
  let C : Completion U := ⟨label, fun s => hb.observed_completion
    (fun x _ i => hinfl i x) (cert.reachable hinfl s) (cert.commonFixed hinfl s)⟩
  exact C.monotone

theorem Certificate.monotone_iff_leastClosure (cert : Certificate U label)
    (hinfl : ∀ i s, s ≤ U i s) : Monotone label ↔ ∀ s, LeastClosure U s :=
  (cert.monotone_iff_barrier hinfl).trans (barrier_iff_all_leastClosure hinfl)

end Finite

/-- Existing completion evidence supplies the same two local obligations. -/
def ofCompletion [PartialOrder α] (C : Completion U) (hb : Barrier U)
    (hinfl : ∀ i s, s ≤ U i s) : Certificate U C.endpoint where
  fixed s hs := (C.fixed_iff s).mpr hs
  action := C.action_invariant hb hinfl

/-- Enumerates label obligations only. Termination remains a soundness premise. -/
def check [Fintype α] [Fintype ι] [DecidableEq α]
    (U : ι → α → α) (label : α → α) : Bool :=
  decide ((∀ s, CommonFixed U s → label s = s) ∧ ∀ i s, label (U i s) = label s)

theorem check_iff [Fintype α] [Fintype ι] [DecidableEq α] :
    check U label = true ↔ Certificate U label := by
  simp only [check, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.fixed, h.action⟩⟩

end MinervaOrder.FairClosure.NormalForm

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.word_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.word_invariant

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.reachable_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.reachable_invariant

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.terminal_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.terminal_eq

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.fair_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.fair_stabilizes

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.determinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.determinate

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.terminal

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.reachable

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.commonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.commonFixed

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.reduces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.reduces

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.confluent

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.inflationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.inflationary

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.leastCommonFixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.leastCommonFixed

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.barrier

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.leastClosure

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.monotone_iff_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.monotone_iff_barrier

/-- info: 'MinervaOrder.FairClosure.NormalForm.Certificate.monotone_iff_leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.Certificate.monotone_iff_leastClosure

/-- info: 'MinervaOrder.FairClosure.NormalForm.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.NormalForm.check_iff
