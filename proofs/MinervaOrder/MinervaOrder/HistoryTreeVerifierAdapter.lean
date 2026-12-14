/-
The strict-size verifier adapter (S648-S649, S654, S657, ruling R-183).

The arithmetic verifier chooses one seed source and one orientation for every
remaining proof item. This module reifies those choices as the intrinsic plan
consumed by the constructive fold-comparison kernel. Plan construction is
hash-free; evaluation is connected to `runWalk` by a separate theorem.

Accepted transcripts over a canonical later root agree with the canonical
earlier root and generated proof or expose a collision at an intrinsic verifier
step. Tagged-tree binding, byte adequacy, and source correspondence stay in
separate modules so their assumptions and provenance cannot bleed into this
adapter.
-/
import MinervaOrder.HistoryTreeCompleteness
import MinervaOrder.HistoryTreeSoundness

namespace MinervaOrder.HistoryTree

universe u v

variable {SeedTag : Type u} {α : Type v}

/-- The verifier's two seed-provenance cases for a strict proof. -/
inductive VerifierSeedMode where
  | claimedEarlier
  | proofHead
deriving DecidableEq

/-- Proof items consumed before the sibling walk begins. -/
def VerifierSeedMode.proofItems : VerifierSeedMode → ℕ
  | .claimedEarlier => 0
  | .proofHead => 1

/-- The exact new-accumulator orientations forced by an index walk. -/
def walkOrientations (f s : ℕ) : List NewOrientation :=
  if _hs : s = 0 then []
  else if f % 2 = 1 then
    .siblingLeft :: walkOrientations (f / 2) (s / 2)
  else if f = s then
    .siblingLeft :: walkOrientations
      (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1))
  else .siblingRight :: walkOrientations (f / 2) (s / 2)
termination_by s
decreasing_by
  · omega
  · subst f
    exact shiftRight_trailingZeros_succ_lt (by omega)
  · omega

theorem walkOrientations_zero (f : ℕ) : walkOrientations f 0 = [] := by
  rw [walkOrientations, dif_pos rfl]

theorem walkOrientations_odd {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 1) :
    walkOrientations f s = .siblingLeft :: walkOrientations (f / 2) (s / 2) := by
  rw [walkOrientations, dif_neg hs, if_pos hf]

theorem walkOrientations_even_eq {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0)
    (hfs : f = s) :
    walkOrientations f s = .siblingLeft :: walkOrientations
      (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) := by
  rw [walkOrientations, dif_neg hs, if_neg (by omega), if_pos hfs]

theorem walkOrientations_right {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0)
    (hfs : f ≠ s) :
    walkOrientations f s = .siblingRight :: walkOrientations (f / 2) (s / 2) := by
  rw [walkOrientations, dif_neg hs, if_neg (by omega), if_neg hfs]

/-- Append orientations in transcript-consumption order. -/
def FoldPlan.extend : FoldPlan SeedTag → List NewOrientation → FoldPlan SeedTag
  | prior, [] => prior
  | prior, orientation :: rest => extend (.snoc prior orientation) rest

/-- Extending a plan preserves its seed provenance. -/
theorem FoldPlan.extend_seedTag (prior : FoldPlan SeedTag)
    (orientations : List NewOrientation) :
    (prior.extend orientations).seedTag = prior.seedTag := by
  induction orientations generalizing prior with
  | nil => rfl
  | cons orientation rest ih =>
      simpa [FoldPlan.extend, FoldPlan.seedTag] using ih (.snoc prior orientation)

/-- Append the index walk's orientations to an existing plan. -/
def walkPlanFrom (prior : FoldPlan SeedTag) (f s : ℕ) : FoldPlan SeedTag :=
  prior.extend (walkOrientations f s)

theorem walkPlanFrom_zero (prior : FoldPlan SeedTag) (f : ℕ) :
    walkPlanFrom prior f 0 = prior := by
  rw [walkPlanFrom, walkOrientations_zero, FoldPlan.extend]

theorem walkPlanFrom_odd {f s : ℕ} (prior : FoldPlan SeedTag)
    (hs : s ≠ 0) (hf : f % 2 = 1) :
    walkPlanFrom prior f s =
      walkPlanFrom (.snoc prior .siblingLeft) (f / 2) (s / 2) := by
  rw [walkPlanFrom, walkOrientations_odd hs hf, FoldPlan.extend, walkPlanFrom]

theorem walkPlanFrom_even_eq {f s : ℕ} (prior : FoldPlan SeedTag)
    (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f = s) :
    walkPlanFrom prior f s =
      walkPlanFrom (.snoc prior .siblingLeft)
        (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1)) := by
  rw [walkPlanFrom, walkOrientations_even_eq hs hf hfs, FoldPlan.extend, walkPlanFrom]

theorem walkPlanFrom_right {f s : ℕ} (prior : FoldPlan SeedTag)
    (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f ≠ s) :
    walkPlanFrom prior f s =
      walkPlanFrom (.snoc prior .siblingRight) (f / 2) (s / 2) := by
  rw [walkPlanFrom, walkOrientations_right hs hf hfs, FoldPlan.extend, walkPlanFrom]

/-- The orientation trace has exactly the verifier's loop length. -/
theorem walkOrientations_length (f s : ℕ) :
    (walkOrientations f s).length = walkLen f s := by
  induction s using Nat.strong_induction_on generalizing f with
  | h s ih =>
    by_cases hs : s = 0
    · subst s
      rw [walkOrientations_zero, walkLen_zero, List.length_nil]
    · rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
      · by_cases hfs : f = s
        · rw [walkOrientations_even_eq hs hfe hfs, walkLen_even_eq hs hfe hfs,
            List.length_cons, ih (s / 2 ^ (trailingZeros f + 1)) (by
              subst f
              exact shiftRight_trailingZeros_succ_lt hs)]
        · rw [walkOrientations_right hs hfe hfs, walkLen_right hs hfe hfs,
            List.length_cons, ih (s / 2) (by omega)]
      · rw [walkOrientations_odd hs hfo, walkLen_odd hs hfo, List.length_cons,
          ih (s / 2) (by omega)]

theorem FoldPlan.extend_stepCount (prior : FoldPlan SeedTag)
    (orientations : List NewOrientation) :
    (prior.extend orientations).stepCount = prior.stepCount + orientations.length := by
  induction orientations generalizing prior with
  | nil => simp [FoldPlan.extend]
  | cons orientation rest ih =>
      rw [FoldPlan.extend, ih, FoldPlan.stepCount, List.length_cons]
      omega

/-- The planner appends exactly the number of transitions forced by `walkLen`. -/
theorem walkPlanFrom_stepCount (prior : FoldPlan SeedTag) (f s : ℕ) :
    (walkPlanFrom prior f s).stepCount = prior.stepCount + walkLen f s := by
  rw [walkPlanFrom, FoldPlan.extend_stepCount, walkOrientations_length]

/-- Seed provenance is determined solely by the earlier checkpoint size. -/
def verifierSeedMode (m : ℕ) : VerifierSeedMode :=
  if pow2 m then .claimedEarlier else .proofHead

/-- The normalized earlier-side counter at verifier entry. -/
def verifierFirstIndex (m : ℕ) : ℕ :=
  (m - 1) / 2 ^ trailingOnes (m - 1)

/-- The normalized total-side counter at verifier entry. -/
def verifierTotalIndex (m n : ℕ) : ℕ :=
  (n - 1) / 2 ^ trailingOnes (m - 1)

/-- The seed-tagged intrinsic plan forced by a strict verifier size pair. -/
def verifierPlan (m n : ℕ) : FoldPlan VerifierSeedMode :=
  walkPlanFrom (.seed (verifierSeedMode m))
    (verifierFirstIndex m) (verifierTotalIndex m n)

/-- The verifier plan retains the size-selected seed provenance. -/
theorem verifierPlan_seedTag (m n : ℕ) :
    (verifierPlan m n).seedTag = verifierSeedMode m := by
  rw [verifierPlan, walkPlanFrom, FoldPlan.extend_seedTag]
  rfl

/-- Seed consumption plus sibling steps is the verifier's exact proof length. -/
theorem verifierPlan_transcriptLength (m n : ℕ) :
    (verifierSeedMode m).proofItems + (verifierPlan m n).stepCount =
      consistencyLength m n := by
  rw [verifierPlan, walkPlanFrom_stepCount]
  unfold verifierSeedMode VerifierSeedMode.proofItems FoldPlan.stepCount
  unfold verifierFirstIndex verifierTotalIndex consistencyLength
  by_cases hp : pow2 m <;> simp [hp]

/-- Consume equally sized orientation and sibling lists into normalized inputs. -/
def normalizeOrientations {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) :
    (orientations : List NewOrientation) → (path : List α) →
      path.length = orientations.length →
      NormalizedInputs α (prior.extend orientations)
  | [], [], _ => inputs
  | [], _ :: _, exact => by simp at exact
  | _ :: _, [], exact => by simp at exact
  | orientation :: orientations, sibling :: path, exact =>
      normalizeOrientations (.snoc (orientation := orientation) inputs sibling)
        orientations path (by simp only [List.length_cons] at exact ⊢; omega)

theorem normalizeOrientations_proof_irrel
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    (orientations : List NewOrientation) (path : List α)
    (first second : path.length = orientations.length) :
    normalizeOrientations inputs orientations path first =
      normalizeOrientations inputs orientations path second := by
  cases Subsingleton.elim first second
  rfl

/-- Normalization preserves every value in seed-first consumption order. -/
theorem NormalizedInputs.toList_normalizeOrientations
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) :
    ∀ orientations path exact,
      (normalizeOrientations inputs orientations path exact).toList =
        inputs.toList ++ path := by
  intro orientations
  induction orientations generalizing prior inputs with
  | nil =>
      intro path exact
      cases path with
      | nil => simp only [normalizeOrientations, List.append_nil]; rfl
      | cons _ _ => simp at exact
  | cons orientation orientations ih =>
      intro path exact
      cases path with
      | nil => simp at exact
      | cons sibling path =>
          have pathExact : path.length = orientations.length := by
            simp only [List.length_cons] at exact
            omega
          have hrec := ih
            (.snoc (orientation := orientation) inputs sibling) path pathExact
          simp only [normalizeOrientations, FoldPlan.extend]
          rw [normalizeOrientations_proof_irrel _ _ _ _ pathExact, hrec]
          simp only [NormalizedInputs.toList, List.append_assoc, List.singleton_append]

/-- Evaluate an orientation trace. Length-mismatched cases are unreachable here. -/
def evalOrientationPath (node : α → α → α) : α → List NewOrientation → List α → α
  | acc, [], _ => acc
  | acc, _ :: _, [] => acc
  | acc, orientation :: orientations, sibling :: path =>
      evalOrientationPath node
        (applyNode node (orientedInput orientation acc sibling)) orientations path

/-- Erasing the dependent plan preserves normalized evaluation. -/
theorem eval_normalizeOrientations (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) :
    ∀ orientations path exact,
      evalNew node (normalizeOrientations inputs orientations path exact) =
        evalOrientationPath node (evalNew node inputs) orientations path := by
  intro orientations
  induction orientations generalizing prior inputs with
  | nil =>
      intro path exact
      cases path with
      | nil => rfl
      | cons _ _ => simp at exact
  | cons orientation orientations ih =>
      intro path exact
      cases path with
      | nil => simp at exact
      | cons sibling path =>
          have pathExact : path.length = orientations.length := by
            simp only [List.length_cons] at exact
            omega
          have hrec := ih
            (.snoc (orientation := orientation) inputs sibling) path pathExact
          simpa only [normalizeOrientations, evalOrientationPath, FoldPlan.extend,
            evalNew] using hrec

/-- Consume an exactly sized sibling path into its plan-indexed fold inputs. -/
def normalizeWalkFrom {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) (f s : ℕ)
    (path : List α) (exact : path.length = walkLen f s) :
    NormalizedInputs α (walkPlanFrom prior f s) :=
  normalizeOrientations inputs (walkOrientations f s) path
    (exact.trans (walkOrientations_length f s).symm)

/-- Walk normalization preserves its seed and path without duplication or omission. -/
theorem NormalizedInputs.toList_normalizeWalkFrom
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    (f s : ℕ) (path : List α) (exact : path.length = walkLen f s) :
    (normalizeWalkFrom inputs f s path exact).toList = inputs.toList ++ path := by
  apply NormalizedInputs.toList_normalizeOrientations

theorem eval_normalizeWalkFrom (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    (f s : ℕ) (path : List α) (exact : path.length = walkLen f s) :
    evalNew node (normalizeWalkFrom inputs f s path exact) =
      evalOrientationPath node (evalNew node inputs) (walkOrientations f s) path := by
  apply eval_normalizeOrientations

theorem eval_normalizeWalkFrom_proof_irrel (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    (f s : ℕ) (path : List α)
    (first second : path.length = walkLen f s) :
    evalNew node (normalizeWalkFrom inputs f s path first) =
      evalNew node (normalizeWalkFrom inputs f s path second) := by
  rw [eval_normalizeWalkFrom]

theorem eval_normalizeWalkFrom_zero (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) (f : ℕ)
    (exact : ([] : List α).length = walkLen f 0) :
    evalNew node (normalizeWalkFrom inputs f 0 [] exact) = evalNew node inputs := by
  rw [eval_normalizeWalkFrom, walkOrientations_zero]
  rfl

theorem eval_normalizeWalkFrom_odd (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 1) (sibling : α) (rest : List α)
    (exact : (sibling :: rest).length = walkLen f s)
    (restExact : rest.length = walkLen (f / 2) (s / 2)) :
    evalNew node (normalizeWalkFrom inputs f s (sibling :: rest) exact) =
      evalNew node
        (normalizeWalkFrom (.snoc (orientation := .siblingLeft) inputs sibling)
          (f / 2) (s / 2) rest restExact) := by
  rw [eval_normalizeWalkFrom, eval_normalizeWalkFrom, walkOrientations_odd hs hf]
  rfl

theorem eval_normalizeWalkFrom_even_eq (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f = s)
    (sibling : α) (rest : List α)
    (exact : (sibling :: rest).length = walkLen f s)
    (restExact : rest.length = walkLen (f / 2 ^ (trailingZeros f + 1))
      (s / 2 ^ (trailingZeros f + 1))) :
    evalNew node (normalizeWalkFrom inputs f s (sibling :: rest) exact) =
      evalNew node (normalizeWalkFrom (.snoc (orientation := .siblingLeft) inputs sibling)
        (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1))
        rest restExact) := by
  rw [eval_normalizeWalkFrom, eval_normalizeWalkFrom,
    walkOrientations_even_eq hs hf hfs]
  rfl

theorem eval_normalizeWalkFrom_right (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior)
    {f s : ℕ} (hs : s ≠ 0) (hf : f % 2 = 0) (hfs : f ≠ s)
    (sibling : α) (rest : List α)
    (exact : (sibling :: rest).length = walkLen f s)
    (restExact : rest.length = walkLen (f / 2) (s / 2)) :
    evalNew node (normalizeWalkFrom inputs f s (sibling :: rest) exact) =
      evalNew node
        (normalizeWalkFrom (.snoc (orientation := .siblingRight) inputs sibling)
          (f / 2) (s / 2) rest restExact) := by
  rw [eval_normalizeWalkFrom, eval_normalizeWalkFrom,
    walkOrientations_right hs hf hfs]
  rfl

/-- Normalize a strict proof, retaining whether its seed was transmitted. -/
def normalizeStrictProof (m n : ℕ) (earlier : α) (proof : List α)
    (exact : proof.length = consistencyLength m n) :
    NormalizedInputs α (verifierPlan m n) := by
  by_cases hp : pow2 m
  · have hpath : proof.length = walkLen (verifierFirstIndex m) (verifierTotalIndex m n) := by
      unfold consistencyLength at exact
      rw [if_pos hp, zero_add] at exact
      simpa only [verifierFirstIndex, verifierTotalIndex] using exact
    exact normalizeWalkFrom ((.seed earlier) :
      NormalizedInputs α (.seed (verifierSeedMode m)))
      (verifierFirstIndex m) (verifierTotalIndex m n) proof hpath
  · cases proof with
    | nil =>
        unfold consistencyLength at exact
        rw [if_neg hp] at exact
        simp only [List.length_nil] at exact
        omega
    | cons seed path =>
        have hpath : path.length = walkLen (verifierFirstIndex m) (verifierTotalIndex m n) := by
          unfold consistencyLength at exact
          rw [if_neg hp] at exact
          simp only [List.length_cons] at exact
          simpa only [verifierFirstIndex, verifierTotalIndex] using (show
            path.length = walkLen ((m - 1) / 2 ^ trailingOnes (m - 1))
              ((n - 1) / 2 ^ trailingOnes (m - 1)) from by omega)
        exact normalizeWalkFrom ((.seed seed) :
          NormalizedInputs α (.seed (verifierSeedMode m)))
          (verifierFirstIndex m) (verifierTotalIndex m n) path hpath

/-- A claimed-earlier seed is the only normalized value not transmitted. -/
theorem NormalizedInputs.toList_normalizeStrictProof_pow2
    {m n : ℕ} (earlier : α) (proof : List α) (hp : pow2 m)
    (exact : proof.length = consistencyLength m n) :
    (normalizeStrictProof m n earlier proof exact).toList = earlier :: proof := by
  rw [normalizeStrictProof]
  simp only [hp, ↓reduceDIte]
  change (normalizeWalkFrom
    ((.seed earlier) : NormalizedInputs α (.seed (verifierSeedMode m)))
    (verifierFirstIndex m) (verifierTotalIndex m n) proof _).toList = earlier :: proof
  rw [NormalizedInputs.toList_normalizeWalkFrom]
  rfl

/-- A transmitted seed makes the normalized values exactly the raw proof. -/
theorem NormalizedInputs.toList_normalizeStrictProof_not_pow2
    {m n : ℕ} (earlier : α) (proof : List α) (hp : ¬pow2 m)
    (exact : proof.length = consistencyLength m n) :
    (normalizeStrictProof m n earlier proof exact).toList = proof := by
  cases proof with
  | nil =>
      unfold consistencyLength at exact
      rw [if_neg hp] at exact
      simp at exact
      omega
  | cons seed path =>
      rw [normalizeStrictProof]
      simp only [hp, ↓reduceDIte]
      change (normalizeWalkFrom
        ((.seed seed) : NormalizedInputs α (.seed (verifierSeedMode m)))
        (verifierFirstIndex m) (verifierTotalIndex m n) path _).toList = seed :: path
      rw [NormalizedInputs.toList_normalizeWalkFrom]
      rfl

/-- Equal normalized strict inputs determine equal transmitted proofs. -/
theorem normalizeStrictProof_injective
    {m n : ℕ} {firstEarlier secondEarlier : α} {firstProof secondProof : List α}
    (firstExact : firstProof.length = consistencyLength m n)
    (secondExact : secondProof.length = consistencyLength m n)
    (normalizedEq :
      normalizeStrictProof m n firstEarlier firstProof firstExact =
        normalizeStrictProof m n secondEarlier secondProof secondExact) :
    firstProof = secondProof := by
  have valuesEq := congrArg (fun inputs => inputs.toList) normalizedEq
  by_cases hp : pow2 m
  · rw [NormalizedInputs.toList_normalizeStrictProof_pow2 firstEarlier firstProof hp,
      NormalizedInputs.toList_normalizeStrictProof_pow2 secondEarlier secondProof hp] at valuesEq
    exact (List.cons.inj valuesEq).2
  · simpa only [NormalizedInputs.toList_normalizeStrictProof_not_pow2
      firstEarlier firstProof hp,
      NormalizedInputs.toList_normalizeStrictProof_not_pow2
        secondEarlier secondProof hp] using valuesEq

/-- A fold collision tied to the exact raw verifier transcripts. -/
structure VerifierCollisionTrace (node : α → α → α) (m n : ℕ)
    (firstEarlier secondEarlier : α) (firstProof secondProof : List α) where
  firstExact : firstProof.length = consistencyLength m n
  secondExact : secondProof.length = consistencyLength m n
  fold : FoldCollisionTrace node
    (normalizeStrictProof m n firstEarlier firstProof firstExact)
    (normalizeStrictProof m n secondEarlier secondProof secondExact)

/-- The abstract collision carried by a verifier trace. -/
def VerifierCollisionTrace.collision {node : α → α → α} {m n : ℕ}
    {firstEarlier secondEarlier : α} {firstProof secondProof : List α}
    (trace : VerifierCollisionTrace node m n firstEarlier secondEarlier
      firstProof secondProof) : NodeCollision node :=
  trace.fold.collision

/-- Rendered collision provenance in raw verifier-proof coordinates. -/
structure VerifierCollisionOrigin where
  seedMode : VerifierSeedMode
  orientation : NewOrientation
  proofIndex : ℕ
  rootwardDepth : ℕ
deriving DecidableEq

/-- Derive the raw proof position from the intrinsic fold trace. -/
def VerifierCollisionTrace.origin {node : α → α → α} {m n : ℕ}
    {firstEarlier secondEarlier : α} {firstProof secondProof : List α}
    (trace : VerifierCollisionTrace node m n firstEarlier secondEarlier
      firstProof secondProof) : VerifierCollisionOrigin :=
  let foldOrigin := trace.fold.origin
  {
    seedMode := foldOrigin.seedTag
    orientation := foldOrigin.orientation
    proofIndex := foldOrigin.seedTag.proofItems + foldOrigin.stepFromSeed
    rootwardDepth := foldOrigin.rootwardDepth
  }

/-- A rendered verifier origin names one exact raw proof item. -/
structure VerifierCollisionOriginValidity (m n : ℕ)
    (origin : VerifierCollisionOrigin) : Prop where
  seedMode_eq : origin.seedMode = verifierSeedMode m
  step_matches : ∃ step : FoldStep (verifierPlan m n),
    origin.orientation = step.orientation ∧
      origin.proofIndex = (verifierSeedMode m).proofItems + step.stepFromSeed ∧
      origin.rootwardDepth = step.rootwardDepth
  position_exact : origin.proofIndex + origin.rootwardDepth + 1 = consistencyLength m n

/-- Trace-derived verifier provenance is exact and in bounds. -/
theorem VerifierCollisionTrace.origin_valid {node : α → α → α} {m n : ℕ}
    {firstEarlier secondEarlier : α} {firstProof secondProof : List α}
    (trace : VerifierCollisionTrace node m n firstEarlier secondEarlier
      firstProof secondProof) : VerifierCollisionOriginValidity m n trace.origin := by
  have foldValid := trace.fold.origin_valid
  have seedTagEq := verifierPlan_seedTag m n
  have transcriptLength := verifierPlan_transcriptLength m n
  refine { seedMode_eq := ?_, step_matches := ?_, position_exact := ?_ }
  · exact foldValid.seedTag_eq.trans seedTagEq
  · refine ⟨trace.fold.step, rfl, ?_, rfl⟩
    simp [VerifierCollisionTrace.origin, FoldCollisionTrace.origin,
      verifierPlan_seedTag]
  · simp only [VerifierCollisionTrace.origin]
    exact calc
      trace.fold.origin.seedTag.proofItems + trace.fold.origin.stepFromSeed +
          trace.fold.origin.rootwardDepth + 1 =
          trace.fold.origin.seedTag.proofItems + (verifierPlan m n).stepCount := by
            rw [← foldValid.position_exact]
            omega
      _ = (verifierSeedMode m).proofItems + (verifierPlan m n).stepCount := by
        rw [foldValid.seedTag_eq, seedTagEq]
      _ = consistencyLength m n := transcriptLength

/-- The selected collision step consumes an actual raw proof item. -/
theorem VerifierCollisionTrace.origin_proofIndex_lt {node : α → α → α} {m n : ℕ}
    {firstEarlier secondEarlier : α} {firstProof secondProof : List α}
    (trace : VerifierCollisionTrace node m n firstEarlier secondEarlier
      firstProof secondProof) : trace.origin.proofIndex < consistencyLength m n := by
  have exact := trace.origin_valid.position_exact
  omega

theorem eval_normalizeStrictProof_pow2 (node : α → α → α)
    {m n : ℕ} (earlier : α) (proof : List α) (hp : pow2 m)
    (exact : proof.length = consistencyLength m n)
    (pathExact : proof.length = walkLen (verifierFirstIndex m) (verifierTotalIndex m n)) :
    evalNew node (normalizeStrictProof m n earlier proof exact) =
      evalNew node (normalizeWalkFrom
        ((.seed earlier) : NormalizedInputs α (.seed (verifierSeedMode m)))
        (verifierFirstIndex m) (verifierTotalIndex m n) proof pathExact) := by
  rw [normalizeStrictProof]
  simp only [hp, ↓reduceDIte]
  apply eval_normalizeWalkFrom_proof_irrel

theorem eval_normalizeStrictProof_not_pow2 (node : α → α → α)
    {m n : ℕ} (earlier seed : α) (path : List α) (hp : ¬pow2 m)
    (exact : (seed :: path).length = consistencyLength m n)
    (pathExact : path.length = walkLen (verifierFirstIndex m) (verifierTotalIndex m n)) :
    evalNew node (normalizeStrictProof m n earlier (seed :: path) exact) =
      evalNew node (normalizeWalkFrom
        ((.seed seed) : NormalizedInputs α (.seed (verifierSeedMode m)))
        (verifierFirstIndex m) (verifierTotalIndex m n) path pathExact) := by
  rw [normalizeStrictProof]
  simp only [hp, ↓reduceDIte]
  apply eval_normalizeWalkFrom_proof_irrel

/-- Concrete replay of an exact walk agrees with normalized new-fold evaluation. -/
theorem runWalk_new_accumulator_from (node : α → α → α)
    {prior : FoldPlan SeedTag} (inputs : NormalizedInputs α prior) (path : List α) :
    ∀ oldStart newStart f s oldFinal newFinal finalF
      (exact : path.length = walkLen f s),
      evalNew node inputs = newStart →
      runWalk node (oldStart, newStart) f s path =
        some (oldFinal, newFinal, finalF, 0) →
      evalNew node (normalizeWalkFrom inputs f s path exact) = newFinal := by
  induction path generalizing prior inputs with
  | nil =>
      intro oldStart newStart f s oldFinal newFinal finalF exact hstart hrun
      rw [runWalk_nil] at hrun
      have hs : s = 0 := by
        injection hrun with h1
        injection h1 with _ h2
        injection h2 with _ h3
        injection h3
      subst s
      have hnew : newStart = newFinal := by
        injection hrun with h1
        injection h1 with _ h2
        injection h2
      rw [eval_normalizeWalkFrom_zero]
      exact hstart.trans hnew
  | cons sibling rest ih =>
      intro oldStart newStart f s oldFinal newFinal finalF exact hstart hrun
      rw [runWalk_cons] at hrun
      by_cases hs : s = 0
      · rw [if_pos hs] at hrun
        contradiction
      · rw [if_neg hs] at hrun
        rcases Nat.mod_two_eq_zero_or_one f with hfe | hfo
        · by_cases hfs : f = s
          · rw [if_pos (Or.inr hfs), if_pos hfe] at hrun
            have hrest : rest.length =
                walkLen (f / 2 ^ (trailingZeros f + 1))
                  (s / 2 ^ (trailingZeros f + 1)) := by
              rw [walkLen_even_eq hs hfe hfs] at exact
              simp only [List.length_cons] at exact
              omega
            rw [eval_normalizeWalkFrom_even_eq node inputs hs hfe hfs sibling rest exact hrest]
            apply ih (.snoc (orientation := .siblingLeft) inputs sibling)
              (node sibling oldStart) (node sibling newStart)
              (f / 2 ^ (trailingZeros f + 1)) (s / 2 ^ (trailingZeros f + 1))
              oldFinal newFinal finalF hrest
            · simpa [evalNew, orientedInput, applyNode] using congrArg (node sibling) hstart
            · simpa only [div_pow_div_two] using hrun
          · have houter : ¬(f % 2 = 1 ∨ f = s) := by omega
            rw [if_neg houter] at hrun
            have hrest : rest.length = walkLen (f / 2) (s / 2) := by
              rw [walkLen_right hs hfe hfs] at exact
              simp only [List.length_cons] at exact
              omega
            rw [eval_normalizeWalkFrom_right node inputs hs hfe hfs sibling rest exact hrest]
            apply ih (.snoc (orientation := .siblingRight) inputs sibling)
              oldStart (node newStart sibling) (f / 2) (s / 2)
              oldFinal newFinal finalF hrest
            · simpa [evalNew, orientedInput, applyNode] using
                congrArg (fun acc => node acc sibling) hstart
            · exact hrun
        · rw [if_pos (Or.inl hfo), if_neg (by omega : f % 2 ≠ 0)] at hrun
          have hrest : rest.length = walkLen (f / 2) (s / 2) := by
            rw [walkLen_odd hs hfo] at exact
            simp only [List.length_cons] at exact
            omega
          rw [eval_normalizeWalkFrom_odd node inputs hs hfo sibling rest exact hrest]
          apply ih (.snoc (orientation := .siblingLeft) inputs sibling)
            (node sibling oldStart) (node sibling newStart)
            (f / 2) (s / 2) oldFinal newFinal finalF hrest
          · simpa [evalNew, orientedInput, applyNode] using congrArg (node sibling) hstart
          · exact hrun

/-- `runWalk`'s final new accumulator is the evaluation of its intrinsic plan. -/
theorem runWalk_new_accumulator (node : α → α → α) (tag : SeedTag)
    (oldStart newStart : α) (f s : ℕ) (path : List α)
    (oldFinal newFinal : α) (finalF : ℕ)
    (hrun : runWalk node (oldStart, newStart) f s path =
      some (oldFinal, newFinal, finalF, 0)) :
    evalNew node
      (normalizeWalkFrom
        ((.seed newStart) : NormalizedInputs α (.seed tag)) f s path
        (runWalk_final_zero_length node path _ _ _ _ _ _ hrun)) = newFinal := by
  apply runWalk_new_accumulator_from node _ path oldStart newStart f s
    oldFinal newFinal finalF _ rfl hrun

/-- Strict verifier acceptance anchors the claimed later root to the new fold. -/
theorem verify_strict_new_accumulator (node : α → α → α)
    {m n : ℕ} {earlier later : α} {proof : List α}
    (oldPositive : 1 ≤ m) (strict : m < n)
    (accepted : verify node m n earlier later proof) :
    evalNew node
      (normalizeStrictProof m n earlier proof
        (verify_length node oldPositive strict accepted)) = later := by
  have exact := verify_length node oldPositive strict accepted
  unfold verify at accepted
  rw [if_neg (by omega), if_neg (by omega)] at accepted
  by_cases hp : pow2 m
  · rw [if_pos hp] at accepted
    obtain ⟨oldFinal, newFinal, finalF, hrun, _, hnew⟩ := accepted
    have hpath := runWalk_final_zero_length node proof _ _ _ _ _ _ hrun
    rw [eval_normalizeStrictProof_pow2 node earlier proof hp exact hpath]
    exact (runWalk_new_accumulator node (verifierSeedMode m) earlier earlier
      (verifierFirstIndex m) (verifierTotalIndex m n) proof
      oldFinal newFinal finalF hrun).trans hnew
  · rw [if_neg hp] at accepted
    cases proof with
    | nil => exact accepted.elim
    | cons seed path =>
        obtain ⟨oldFinal, newFinal, finalF, hrun, _, hnew⟩ := accepted
        have hpath := runWalk_final_zero_length node path _ _ _ _ _ _ hrun
        rw [eval_normalizeStrictProof_not_pow2 node earlier seed path hp exact hpath]
        exact (runWalk_new_accumulator node (verifierSeedMode m) seed seed
          (verifierFirstIndex m) (verifierTotalIndex m n) path
          oldFinal newFinal finalF hrun).trans hnew

/-- With a transmitted seed, one proof and later root determine the earlier root. -/
theorem verify_strict_earlier_unique_not_pow2 (node : α → α → α)
    {m n : ℕ} {firstEarlier secondEarlier later : α} {proof : List α}
    (oldPositive : 1 ≤ m) (strict : m < n) (notPow2 : ¬pow2 m)
    (firstAccepted : verify node m n firstEarlier later proof)
    (secondAccepted : verify node m n secondEarlier later proof) :
    firstEarlier = secondEarlier := by
  unfold verify at firstAccepted secondAccepted
  rw [if_neg (by omega), if_neg (by omega), if_neg notPow2] at firstAccepted secondAccepted
  cases proof with
  | nil => exact firstAccepted.elim
  | cons seed path =>
      unfold walkAccept at firstAccepted secondAccepted
      obtain ⟨firstOld, firstNew, firstF, firstRun, firstOldEq, _⟩ := firstAccepted
      obtain ⟨secondOld, secondNew, secondF, secondRun, secondOldEq, _⟩ := secondAccepted
      have statesEq : (firstOld, firstNew, firstF, 0) =
          (secondOld, secondNew, secondF, 0) :=
        Option.some.inj (firstRun.symm.trans secondRun)
      exact firstOldEq.symm.trans ((congrArg Prod.fst statesEq).trans secondOldEq)

/-- Agreement with the canonical transcript for one concrete leaf sequence. -/
structure CanonicalTranscriptAgreement (claimedEarlier canonicalEarlier : α)
    (proof canonicalProof : List α) : Prop where
  oldRoot_eq : claimedEarlier = canonicalEarlier
  proof_eq : proof = canonicalProof

/-- An accepted strict transcript with a canonical later root either agrees
with the generated transcript completely or exposes a node collision. -/
def verify_strict_generated_agreement (node : α → α → α)
    (explain : ExplainNodeEq node) (leaves : List α) (m : ℕ)
    {earlier : α} {proof : List α}
    (oldPositive : 1 ≤ m) (strict : m < leaves.length)
    (accepted : verify node m leaves.length earlier (head ε node leaves) proof) :
    Outcome
      (CanonicalTranscriptAgreement earlier (head ε node (leaves.take m))
        proof (subproof ε node leaves m true))
      (VerifierCollisionTrace node m leaves.length earlier
        (head ε node (leaves.take m)) proof (subproof ε node leaves m true)) := by
  let canonicalEarlier := head ε node (leaves.take m)
  let canonicalProof := subproof ε node leaves m true
  have canonicalAccepted :
      verify node m leaves.length canonicalEarlier (head ε node leaves) canonicalProof := by
    exact verify_subproof ε node leaves m oldPositive (by omega)
  have acceptedExact := verify_length node oldPositive strict accepted
  have canonicalExact := verify_length node oldPositive strict canonicalAccepted
  let acceptedInputs := normalizeStrictProof m leaves.length earlier proof acceptedExact
  let canonicalInputs :=
    normalizeStrictProof m leaves.length canonicalEarlier canonicalProof canonicalExact
  have rootsEq : evalNew node acceptedInputs = evalNew node canonicalInputs :=
    (verify_strict_new_accumulator node oldPositive strict accepted).trans
      (verify_strict_new_accumulator node oldPositive strict canonicalAccepted).symm
  match comparison : compareNewFold node explain acceptedInputs canonicalInputs rootsEq with
  | .bad collision =>
      exact .bad { firstExact := acceptedExact, secondExact := canonicalExact, fold := collision }
  | .ok inputsEq =>
      have proofEq : proof = canonicalProof :=
        normalizeStrictProof_injective acceptedExact canonicalExact inputsEq
      have earlierEq : earlier = canonicalEarlier := by
        by_cases hp : pow2 m
        · have valuesEq := congrArg (fun inputs => inputs.toList) inputsEq
          rw [NormalizedInputs.toList_normalizeStrictProof_pow2 earlier proof hp,
            NormalizedInputs.toList_normalizeStrictProof_pow2
              canonicalEarlier canonicalProof hp] at valuesEq
          exact (List.cons.inj valuesEq).1
        · apply verify_strict_earlier_unique_not_pow2 node oldPositive strict hp accepted
          simpa only [proofEq] using canonicalAccepted
      exact .ok { oldRoot_eq := earlierEq, proof_eq := proofEq }

/-- Disagreement with the generated transcript yields a verifier-located collision. -/
def verify_strict_generated_collision (node : α → α → α)
    (explain : ExplainNodeEq node) (leaves : List α) (m : ℕ)
    {earlier : α} {proof : List α}
    (oldPositive : 1 ≤ m) (strict : m < leaves.length)
    (accepted : verify node m leaves.length earlier (head ε node leaves) proof)
    (disagrees : ¬CanonicalTranscriptAgreement earlier (head ε node (leaves.take m))
      proof (subproof ε node leaves m true)) :
    VerifierCollisionTrace node m leaves.length earlier
      (head ε node (leaves.take m)) proof (subproof ε node leaves m true) :=
  match verify_strict_generated_agreement node explain leaves m
      oldPositive strict accepted with
  | .ok agreement => False.elim (disagrees agreement)
  | .bad collision => collision

/-- Two accepted strict proofs agree or expose a verifier-located collision. -/
def verify_strict_transcript_unique (node : α → α → α) (explain : ExplainNodeEq node)
    {m n : ℕ} {earlier later : α} {firstProof secondProof : List α}
    (oldPositive : 1 ≤ m) (strict : m < n)
    (firstAccepted : verify node m n earlier later firstProof)
    (secondAccepted : verify node m n earlier later secondProof) :
    Outcome (firstProof = secondProof)
      (VerifierCollisionTrace node m n earlier earlier firstProof secondProof) :=
  let firstExact := verify_length node oldPositive strict firstAccepted
  let secondExact := verify_length node oldPositive strict secondAccepted
  let firstInputs := normalizeStrictProof m n earlier firstProof firstExact
  let secondInputs := normalizeStrictProof m n earlier secondProof secondExact
  let rootsEq : evalNew node firstInputs = evalNew node secondInputs :=
    (verify_strict_new_accumulator node oldPositive strict firstAccepted).trans
      (verify_strict_new_accumulator node oldPositive strict secondAccepted).symm
  match compareNewFold node explain firstInputs secondInputs rootsEq with
  | .bad collision =>
      .bad { firstExact, secondExact, fold := collision }
  | .ok inputsEq =>
      .ok (normalizeStrictProof_injective firstExact secondExact inputsEq)

/-- Distinct accepted strict proofs expose a verifier-located collision. -/
def verify_strict_transcript_collision (node : α → α → α) (explain : ExplainNodeEq node)
    {m n : ℕ} {earlier later : α} {firstProof secondProof : List α}
    (oldPositive : 1 ≤ m) (strict : m < n)
    (firstAccepted : verify node m n earlier later firstProof)
    (secondAccepted : verify node m n earlier later secondProof)
    (proofsDiffer : firstProof ≠ secondProof) :
    VerifierCollisionTrace node m n earlier earlier firstProof secondProof :=
  match verify_strict_transcript_unique node explain oldPositive strict
      firstAccepted secondAccepted with
  | .ok proofsEq => False.elim (proofsDiffer proofsEq)
  | .bad collision => collision

private def decimalNode (left right : ℕ) : ℕ := 10 * left + right

private def zeroNode (_left _right : ℕ) : ℕ := 0

private theorem decimalFourPow2 : pow2 4 := by native_decide

private theorem decimalThreeNotPow2 : ¬pow2 3 := by native_decide

example : walkPlanFrom (.seed ()) 1 3 =
    .snoc (.snoc (.seed ()) .siblingLeft) .siblingRight := by native_decide

example : walkPlanFrom (.seed ()) 2 2 =
    .snoc (.seed ()) .siblingLeft := by native_decide

example : walkPlanFrom (.seed ()) 0 1 =
    .snoc (.seed ()) .siblingRight := by native_decide

example : verifierSeedMode 4 = .claimedEarlier := by native_decide

example : verifierSeedMode 3 = .proofHead := by native_decide

private theorem decimalPowerProofAccepted : verify decimalNode 4 5 2 23 [3] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_pos decimalFourPow2]
  unfold walkAccept
  exact ⟨2, 23, 0, by native_decide, rfl, rfl⟩

private theorem decimalProofHeadAccepted : verify decimalNode 3 4 42 63 [2, 3, 4] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_neg decimalThreeNotPow2]
  unfold walkAccept
  exact ⟨42, 63, 0, by native_decide, rfl, rfl⟩

private theorem zeroPowerFirstAccepted : verify zeroNode 4 5 0 0 [1] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_pos decimalFourPow2]
  unfold walkAccept
  exact ⟨0, 0, 0, by native_decide, rfl, rfl⟩

private theorem zeroPowerSecondAccepted : verify zeroNode 4 5 0 0 [2] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_pos decimalFourPow2]
  unfold walkAccept
  exact ⟨0, 0, 0, by native_decide, rfl, rfl⟩

private def zeroCanonicalLeaves : List ℕ := [9, 8, 7, 6, 5]

private theorem zeroGeneratedPowerForgedAccepted :
    verify zeroNode 4 zeroCanonicalLeaves.length 1
      (head 0 zeroNode zeroCanonicalLeaves) [7] := by
  unfold verify
  rw [if_neg (by native_decide), if_neg (by native_decide), if_pos decimalFourPow2]
  unfold walkAccept
  exact ⟨1, 0, 0, by native_decide, rfl, by native_decide⟩

private theorem zeroProofHeadFirstAccepted : verify zeroNode 3 4 0 0 [1, 2, 3] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_neg decimalThreeNotPow2]
  unfold walkAccept
  exact ⟨0, 0, 0, by native_decide, rfl, rfl⟩

private theorem zeroProofHeadSecondAccepted : verify zeroNode 3 4 0 0 [4, 5, 6] := by
  unfold verify
  rw [if_neg (by omega), if_neg (by omega), if_neg decimalThreeNotPow2]
  unfold walkAccept
  exact ⟨0, 0, 0, by native_decide, rfl, rfl⟩

private def zeroCanonicalHeadLeaves : List ℕ := [9, 8, 7, 6]

private theorem zeroGeneratedHeadForgedAccepted :
    verify zeroNode 3 zeroCanonicalHeadLeaves.length 0
      (head 0 zeroNode zeroCanonicalHeadLeaves) [1, 2, 3] := by
  unfold verify
  rw [if_neg (by native_decide), if_neg (by native_decide), if_neg decimalThreeNotPow2]
  unfold walkAccept
  exact ⟨0, 0, 0, by native_decide, rfl, by native_decide⟩

example : evalNew decimalNode
    (normalizeStrictProof 4 5 2 [3] (by native_decide)) = 23 := by native_decide

example : evalNew decimalNode
    (normalizeStrictProof 3 4 42 [2, 3, 4] (by native_decide)) = 63 := by native_decide

example : evalNew decimalNode
    (normalizeStrictProof 4 5 2 [3]
      (verify_length decimalNode (by omega) (by omega) decimalPowerProofAccepted)) = 23 :=
  verify_strict_new_accumulator decimalNode (by omega) (by omega) decimalPowerProofAccepted

example : evalNew decimalNode
    (normalizeStrictProof 3 4 42 [2, 3, 4]
      (verify_length decimalNode (by omega) (by omega) decimalProofHeadAccepted)) = 63 :=
  verify_strict_new_accumulator decimalNode (by omega) (by omega) decimalProofHeadAccepted

example : Outcome ([3] = [3])
    (VerifierCollisionTrace decimalNode 4 5 2 2 [3] [3]) :=
  verify_strict_transcript_unique decimalNode (explainNodeEqOfDecidable decimalNode)
    (by omega) (by omega) decimalPowerProofAccepted decimalPowerProofAccepted

example : Outcome ([2, 3, 4] = [2, 3, 4])
    (VerifierCollisionTrace decimalNode 3 4 42 42 [2, 3, 4] [2, 3, 4]) :=
  verify_strict_transcript_unique decimalNode (explainNodeEqOfDecidable decimalNode)
    (by omega) (by omega) decimalProofHeadAccepted decimalProofHeadAccepted

private def zeroPowerCollision : VerifierCollisionTrace zeroNode 4 5 0 0 [1] [2] :=
  verify_strict_transcript_collision zeroNode (explainNodeEqOfDecidable zeroNode)
    (by omega) (by omega) zeroPowerFirstAccepted zeroPowerSecondAccepted (by decide)

private def zeroProofHeadCollision :
    VerifierCollisionTrace zeroNode 3 4 0 0 [1, 2, 3] [4, 5, 6] :=
  verify_strict_transcript_collision zeroNode (explainNodeEqOfDecidable zeroNode)
    (by omega) (by omega) zeroProofHeadFirstAccepted zeroProofHeadSecondAccepted (by decide)

/-- A claimed-earlier seed leaves the first sibling at raw proof index zero. -/
example : zeroPowerCollision.origin =
    {
      seedMode := .claimedEarlier
      orientation := .siblingRight
      proofIndex := 0
      rootwardDepth := 0
    } := by native_decide

/-- A transmitted seed shifts the latest sibling to raw proof index two. -/
example : zeroProofHeadCollision.origin =
    {
      seedMode := .proofHead
      orientation := .siblingLeft
      proofIndex := 2
      rootwardDepth := 0
    } := by native_decide

/-- A forged claimed-root seed against a canonical later root yields a collision. -/
example : VerifierCollisionTrace zeroNode 4 zeroCanonicalLeaves.length 1
    (head 0 zeroNode (zeroCanonicalLeaves.take 4)) [7]
    (subproof 0 zeroNode zeroCanonicalLeaves 4 true) :=
  verify_strict_generated_collision zeroNode (explainNodeEqOfDecidable zeroNode)
    zeroCanonicalLeaves 4 (by omega) (by native_decide) zeroGeneratedPowerForgedAccepted
    (fun agreement => by
      exact (by native_decide :
        ¬(1 = head 0 zeroNode (zeroCanonicalLeaves.take 4))) agreement.oldRoot_eq)

/-- A forged transmitted seed against a canonical later root yields a collision. -/
example : VerifierCollisionTrace zeroNode 3 zeroCanonicalHeadLeaves.length 0
    (head 0 zeroNode (zeroCanonicalHeadLeaves.take 3)) [1, 2, 3]
    (subproof 0 zeroNode zeroCanonicalHeadLeaves 3 true) :=
  verify_strict_generated_collision zeroNode (explainNodeEqOfDecidable zeroNode)
    zeroCanonicalHeadLeaves 3 (by omega) (by native_decide) zeroGeneratedHeadForgedAccepted
    (fun agreement => by
      exact (by native_decide :
        ¬([1, 2, 3] = subproof 0 zeroNode zeroCanonicalHeadLeaves 3 true))
          agreement.proof_eq)

example : (verifierSeedMode 4).proofItems + (verifierPlan 4 5).stepCount =
    consistencyLength 4 5 := verifierPlan_transcriptLength 4 5

example : (verifierSeedMode 3).proofItems + (verifierPlan 3 4).stepCount =
    consistencyLength 3 4 := verifierPlan_transcriptLength 3 4

end MinervaOrder.HistoryTree

/-! The adapter adds no axioms beyond its imported arithmetic substrate. -/

/-- info: 'MinervaOrder.HistoryTree.runWalk_new_accumulator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_new_accumulator

/-- info: 'MinervaOrder.HistoryTree.verify_strict_new_accumulator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_new_accumulator

/-- info: 'MinervaOrder.HistoryTree.VerifierCollisionTrace.origin_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.VerifierCollisionTrace.origin_valid

/-- info: 'MinervaOrder.HistoryTree.VerifierCollisionTrace.origin_proofIndex_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.VerifierCollisionTrace.origin_proofIndex_lt

/-- info: 'MinervaOrder.HistoryTree.verify_strict_generated_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_generated_agreement

/-- info: 'MinervaOrder.HistoryTree.verify_strict_generated_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_generated_collision

/-- info: 'MinervaOrder.HistoryTree.verify_strict_transcript_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_transcript_unique

/-- info: 'MinervaOrder.HistoryTree.verify_strict_transcript_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_transcript_collision

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_zero

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_odd

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_even_eq

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_right

/-- info: 'MinervaOrder.HistoryTree.FoldPlan.extend_seedTag' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldPlan.extend_seedTag

/-- info: 'MinervaOrder.HistoryTree.walkPlanFrom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkPlanFrom_zero

/-- info: 'MinervaOrder.HistoryTree.walkPlanFrom_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkPlanFrom_odd

/-- info: 'MinervaOrder.HistoryTree.walkPlanFrom_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkPlanFrom_even_eq

/-- info: 'MinervaOrder.HistoryTree.walkPlanFrom_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkPlanFrom_right

/-- info: 'MinervaOrder.HistoryTree.walkOrientations_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkOrientations_length

/-- info: 'MinervaOrder.HistoryTree.FoldPlan.extend_stepCount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.FoldPlan.extend_stepCount

/-- info: 'MinervaOrder.HistoryTree.walkPlanFrom_stepCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.walkPlanFrom_stepCount

/-- info: 'MinervaOrder.HistoryTree.verifierPlan_seedTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifierPlan_seedTag

/-- info: 'MinervaOrder.HistoryTree.verifierPlan_transcriptLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verifierPlan_transcriptLength

/-- info: 'MinervaOrder.HistoryTree.normalizeOrientations_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.normalizeOrientations_proof_irrel

/-- info: 'MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeOrientations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeOrientations

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeOrientations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeOrientations

/-- info: 'MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeWalkFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeWalkFrom

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom_proof_irrel

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom_zero

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom_odd

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom_even_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom_even_eq

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeWalkFrom_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeWalkFrom_right

/-- info: 'MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeStrictProof_pow2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeStrictProof_pow2

/-- info: 'MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeStrictProof_not_pow2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.NormalizedInputs.toList_normalizeStrictProof_not_pow2

/-- info: 'MinervaOrder.HistoryTree.normalizeStrictProof_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.normalizeStrictProof_injective

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeStrictProof_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeStrictProof_pow2

/-- info: 'MinervaOrder.HistoryTree.eval_normalizeStrictProof_not_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.eval_normalizeStrictProof_not_pow2

/-- info: 'MinervaOrder.HistoryTree.runWalk_new_accumulator_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_new_accumulator_from

/-- info: 'MinervaOrder.HistoryTree.verify_strict_earlier_unique_not_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_strict_earlier_unique_not_pow2
