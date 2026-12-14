import Frames

/-!
# T6: linear work

`steps` is the model's counter: calls and loop iterations of the seven functions,
plus one per iteration of the `!`, `unwrap` and `leads` loops (`leads` both in `tail`
and in `block`). Claim: at most `8 * size ts + 2`. The counter does not price Lean's
own evaluation (list appends) or Rust work outside these loops.

Invariant, for a call reading `ts` (size `s`) that returns rest `r`:
* success: `steps + extra + 8 * size r + kS ≤ 8 * s`, where `extra` is twice
  `leadSteps` of the returned tree for `atom`, `unary`, `expression`, `conditional`,
  `clauses` (paid later by the two `leads` tests or by a group around it), with
  `kS` = 5, 4, 2, 6, 7; for `tail`, `extra` is `leadSteps` once (paid by `block`)
  and `kS` = 2; for `block`, `extra` is 0 and `kS` = 8; `chains` has
  `steps + 8 * size r ≤ 8 * s + 1`;
* refusal: `steps ≤ 8 * s + kF`, `kF` = 3 `atom`, 4 `unary`, 5 `expression`,
  0 `chains`, 6 `tail`, 2 `block` and `conditional`, 1 `clauses`.
-/

namespace VavFragment

variable {L : List Tok → Expr → Bool} {M : Nat}

theorem leadSteps_pos (e : Expr) : 1 ≤ leadSteps e := by
  cases e <;> simp [leadSteps]

theorem unwrapSteps_le : ∀ ts : List Tok, unwrapSteps ts ≤ size ts + 1
  | [.group .none g] => by have := unwrapSteps_le g; simp [unwrapSteps, size]; omega
  | [] => by simp [unwrapSteps]
  | [.group .paren _] | [.group .bracket _] | [.group .brace _] => by simp [unwrapSteps]
  | [.ident _] | [.punct _ _] | [.lit _] => by simp [unwrapSteps]
  | _ :: _ :: _ => by simp [unwrapSteps]

theorem unwrapSteps_pos : ∀ ts : List Tok, 1 ≤ unwrapSteps ts
  | [.group .none g] => by simp [unwrapSteps]
  | [] => by simp [unwrapSteps]
  | [.group .paren _] | [.group .bracket _] | [.group .brace _] => by simp [unwrapSteps]
  | [.ident _] | [.punct _ _] | [.lit _] => by simp [unwrapSteps]
  | _ :: _ :: _ => by simp [unwrapSteps]

theorem hiddenSteps_le (ts : List Tok) : hiddenSteps ts ≤ size ts + 1 := by
  cases ts with
  | nil => simp [hiddenSteps]
  | cons t ts => have := unwrapSteps_le [t]; have := size_cons t ts; simp [hiddenSteps]; omega

theorem unwrapSteps_brace : ∀ (t : Tok) (g : List Tok), unwrap [t] = [.group .brace g] →
    unwrapSteps [t] + size g = size [t]
  | .group .brace g', g, h => by simp [unwrap] at h; subst h; simp [unwrapSteps, size]; omega
  | .group .none [t'], g, h => by
    simp only [unwrap] at h; have := unwrapSteps_brace t' g h
    simp [unwrapSteps, size] at this ⊢; omega
  | .group .none [], g, h => by simp [unwrap] at h
  | .group .none (_ :: _ :: _), g, h => by simp [unwrap] at h
  | .group .paren _, _, h | .group .bracket _, _, h => by simp [unwrap] at h
  | .ident _, _, h | .punct _ _, _, h | .lit _, _, h => by simp [unwrap] at h

/-- The lead bound of a chain state. -/
def leadBound : List Expr → List Expr → Nat
  | [], x :: _ => leadSteps x
  | _, _ => 1

theorem leadBound_pos (dis con : List Expr) : 1 ≤ leadBound dis con := by
  unfold leadBound; split
  · exact leadSteps_pos _
  · exact Nat.le_refl _

theorem chain_lead (dis con : List Expr) (hc : con ≠ []) :
    leadSteps (chain .or (dis ++ [chain .and con])) ≤ leadBound dis con := by
  match dis, con, hc with
  | [], [x], _ => simp [chain, leadBound]
  | [], x :: y :: ys, _ => simp [chain, leadSteps, leadBound, leadSteps_pos]
  | _ :: _, _ :: _, _ => simp [chain, leadSteps, leadBound]

theorem leadBound_snoc (dis con : List Expr) (u : Expr) (hc : con ≠ []) :
    leadBound dis (con ++ [u]) = leadBound dis con := by
  match dis, con, hc with
  | [], x :: _, _ => simp [leadBound]
  | _ :: _, _ :: _, _ => simp [leadBound]

/-- The bound for `atom`, `unary`, `expression`, `conditional`, `clauses`. -/
def LeadB (R : Run Expr) (s kS kF : Nat) : Prop :=
  match R.res with
  | .ok (e, r) => R.steps + 2 * leadSteps e + 8 * size r + kS ≤ 8 * s
  | .error _ => R.steps ≤ 8 * s + kF

/-- The bound for `tail`. -/
def TailB (R : Run Expr) (s kS kF : Nat) : Prop :=
  match R.res with
  | .ok (e, r) => R.steps + leadSteps e + 8 * size r + kS ≤ 8 * s
  | .error _ => R.steps ≤ 8 * s + kF

/-- The bound for `block`. -/
def PlainB (R : Run Expr) (s kS kF : Nat) : Prop :=
  match R.res with
  | .ok (_, r) => R.steps + 8 * size r + kS ≤ 8 * s
  | .error _ => R.steps ≤ 8 * s + kF

/-- The bound for `chains`. -/
def ChainB (R : Run Expr) (s lb : Nat) : Prop :=
  match R.res with
  | .ok (e, r) => R.steps + 8 * size r ≤ 8 * s + 1 ∧ leadSteps e ≤ lb
  | .error _ => R.steps ≤ 8 * s

def StepsAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ fr d ts, PlainB (blockI L M n fr d ts) (size ts) 8 2) ∧
  (∀ fr d ts, TailB (tailI L M n fr d ts) (size ts) 2 6) ∧
  (∀ fr d ts, LeadB (expressionI L M n fr d ts) (size ts) 2 5) ∧
  (∀ fr d dis con ts, con ≠ [] →
    ChainB (chainsI L M n fr d dis con ts) (size ts) (leadBound dis con)) ∧
  (∀ fr d ts, LeadB (unaryI L M n fr d ts) (size ts) 4 4) ∧
  (∀ fr d ts, LeadB (atomI L M n fr d ts) (size ts) 5 3) ∧
  (∀ fr d ts, LeadB (conditionalI L M n fr d (.ident wIf :: ts)) (size (.ident wIf :: ts)) 6 2) ∧
  (∀ fr d acc x ts, LeadB (clausesI L M n fr d acc (x :: ts)) (size (x :: ts)) 7 1)

theorem stepsAt : ∀ n, StepsAt L M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp [PlainB, TailB, LeadB, ChainB, blockI, tailI, expressionI, chainsI, unaryI, atomI,
        conditionalI, clausesI]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    have h0 : size ([] : List Tok) = 0 := by simp [size]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- block
      intro fr d ts
      rcases hh : hidden .brace ts with _ | ⟨g, rest⟩
      · simp only [blockI, hh, PlainB]; have := hiddenSteps_le ts; omega
      · obtain ⟨t, rfl, hu⟩ := hidden_brace hh
        have h1 := unwrapSteps_brace t g hu
        have h2 := size_cons t rest
        have h3 := unwrapSteps_pos [t]
        have hT := iT (fr + 1) d g
        simp only [TailB] at hT
        simp only [blockI, hh, hiddenSteps, PlainB]
        rcases hres : (tailI L M n (fr + 1) d g).res with k | ⟨e, _ | ⟨x, xs⟩⟩ <;>
          simp only [hres, h0, resLead] at hT ⊢ <;> omega
    · -- tail
      intro fr d ts
      rw [tailI.eq_def]; dsimp only
      split
      · rename_i w tl
        split
        · rename_i hw; subst hw
          have hI := iI (fr + 1) d tl
          simp only [LeadB] at hI; simp only [TailB]
          rcases hres : (conditionalI L M n (fr + 1) d (Tok.ident wIf :: tl)).res with k | ⟨e, r⟩ <;>
            simp only [hres] at hI ⊢ <;> omega
        · have hE := iE (fr + 1) d (Tok.ident w :: tl)
          simp only [LeadB] at hE; simp only [TailB]
          rcases hres : (expressionI L M n (fr + 1) d (Tok.ident w :: tl)).res with k | ⟨e, r⟩ <;>
            simp only [hres] at hE ⊢
          · omega
          · have := leadSteps_pos e; omega
      · rename_i g tl
        have hA := iA (fr + 1) d (Tok.group .brace g :: tl)
        simp only [LeadB] at hA; simp only [TailB]
        rcases hres : (atomI L M n (fr + 1) d (Tok.group .brace g :: tl)).res with k | ⟨e, r⟩ <;>
          simp only [hres] at hA ⊢ <;> omega
      · rename_i g tl
        have hA := iA (fr + 1) d (Tok.group .none g :: tl)
        simp only [LeadB] at hA
        rcases hres : (atomI L M n (fr + 1) d (Tok.group .none g :: tl)).res with k | ⟨a, rest⟩ <;>
          simp only [hres] at hA ⊢
        · simp only [TailB]; omega
        · split
          · simp only [TailB]; omega
          · have hC := iC (fr + 1) d [] [a] rest (by simp)
            simp only [ChainB, leadBound] at hC; simp only [TailB]
            rcases hres2 : (chainsI L M n (fr + 1) d [] [a] rest).res with k | ⟨e, r⟩ <;>
              simp only [hres2] at hC ⊢ <;> omega
      · have hE := iE (fr + 1) d ts
        simp only [LeadB] at hE; simp only [TailB]
        rcases hres : (expressionI L M n (fr + 1) d ts).res with k | ⟨e, r⟩ <;>
          simp only [hres] at hE ⊢
        · omega
        · have := leadSteps_pos e; omega
    · -- expression
      intro fr d ts
      simp only [expressionI]
      have hU := iU (fr + 1) d ts
      simp only [LeadB] at hU
      rcases hres : (unaryI L M n (fr + 1) d ts).res with k | ⟨u, rest⟩ <;>
        simp only [hres] at hU ⊢
      · simp only [LeadB]; omega
      · have hC := iC (fr + 1) d [] [u] rest (by simp)
        simp only [ChainB, leadBound] at hC; simp only [LeadB]
        rcases hres2 : (chainsI L M n (fr + 1) d [] [u] rest).res with k | ⟨e, r⟩ <;>
          simp only [hres2] at hC ⊢ <;> omega
    · -- chains
      intro fr d dis con ts hc
      have hlb := leadBound_pos dis con
      rw [chainsI.eq_def]; dsimp only
      split
      · rename_i s rest
        have hs : size (Tok.punct .amp true :: Tok.punct .amp s :: rest) = size rest + 2 := by
          simp only [size] <;> omega
        have hU := iU (fr + 1) d rest
        simp only [LeadB] at hU
        rcases hres : (unaryI L M n (fr + 1) d rest).res with k | ⟨u, rest'⟩ <;>
          simp only [hres] at hU ⊢
        · simp only [ChainB]; omega
        · have hC := iC fr d dis (con ++ [u]) rest' (by simp)
          rw [leadBound_snoc _ _ _ hc] at hC
          have := leadSteps_pos u
          simp only [ChainB] at hC ⊢
          rcases hres2 : (chainsI L M n fr d dis (con ++ [u]) rest').res with k | ⟨e, r⟩ <;>
            simp only [hres2] at hC ⊢
          · omega
          · exact ⟨by omega, hC.2⟩
      · rename_i s rest
        have hs : size (Tok.punct .pipe true :: Tok.punct .pipe s :: rest) = size rest + 2 := by
          simp only [size] <;> omega
        have hU := iU (fr + 1) d rest
        simp only [LeadB] at hU
        rcases hres : (unaryI L M n (fr + 1) d rest).res with k | ⟨u, rest'⟩ <;>
          simp only [hres] at hU ⊢
        · simp only [ChainB]; omega
        · have hC := iC fr d (dis ++ [chain .and con]) [u] rest' (by simp)
          have hlb1 : leadBound (dis ++ [chain .and con]) [u] = 1 := by
            cases dis <;> simp [leadBound]
          have hlb' : leadBound (dis ++ [chain .and con]) [u] ≤ leadBound dis con := by
            rw [hlb1]; exact hlb
          have := leadSteps_pos u
          simp only [ChainB] at hC ⊢
          rcases hres2 : (chainsI L M n fr d (dis ++ [chain .and con]) [u] rest').res with
            k | ⟨e, r⟩ <;> simp only [hres2] at hC ⊢
          · omega
          · exact ⟨by omega, by omega⟩
      · simp only [ChainB]; exact ⟨by omega, chain_lead dis con hc⟩
    · -- unary
      intro fr d ts
      simp only [unaryI]
      obtain ⟨ss, hs, hl⟩ := bangs_spec ts
      have hsz := size_append (bangOps ss) (bangs ts).2
      rw [← hs, size_bangOps] at hsz
      have hA := iA (fr + 1) d (bangs ts).2
      simp only [LeadB] at hA ⊢
      rcases hres : (atomI L M n (fr + 1) d (bangs ts).2).res with k | ⟨a, rest⟩ <;>
        simp only [hres] at hA ⊢
      · omega
      · split
        · omega
        · simp only [leadSteps]; have := leadSteps_pos a; omega
    · -- atom
      intro fr d ts
      rw [atomI.eq_def]; dsimp only
      split
      · rename_i w rest
        split
        · rename_i hw; subst hw
          have hI := iI (fr + 1) d rest
          simp only [LeadB] at hI ⊢
          rcases hres : (conditionalI L M n (fr + 1) d (Tok.ident wIf :: rest)).res with
            k | ⟨e, r⟩ <;> simp only [hres] at hI ⊢ <;> omega
        · have hs : size (Tok.ident w :: rest) = size rest + 1 := by simp [size]
          split
          · simp only [LeadB, leadSteps]; omega
          · split
            · simp only [LeadB, leadSteps]; omega
            · split
              · simp only [LeadB]; omega
              · simp only [LeadB, leadSteps]; omega
      · rename_i δ g rest
        have hs : size (Tok.group δ g :: rest) = size g + 1 + size rest := by simp [size]
        split
        · split
          · simp only [LeadB]; omega
          · rename_i d' hn
            have hE := iE (fr + 1) d' g
            simp only [LeadB] at hE
            rcases hres : (expressionI L M n (fr + 1) d' g).res with k | ⟨e, _ | ⟨x, xs⟩⟩ <;>
              simp only [hres, h0] at hE ⊢ <;> simp only [LeadB, leadSteps] <;> omega
        · split
          · simp only [LeadB]; omega
          · rename_i d' hn
            have hE := iE (fr + 1) d' g
            simp only [LeadB] at hE
            rcases hres : (expressionI L M n (fr + 1) d' g).res with k | ⟨e, _ | ⟨x, xs⟩⟩ <;>
              simp only [hres, h0] at hE ⊢ <;> simp only [LeadB, leadSteps] <;> omega
        · split
          · simp only [LeadB]; omega
          · rename_i d' hn
            have hB := iB (fr + 1) d' (Tok.group .brace g :: rest)
            simp only [PlainB] at hB
            rcases hres : (blockI L M n (fr + 1) d' (Tok.group .brace g :: rest)).res with
              k | ⟨e, r⟩ <;> simp only [hres] at hB ⊢ <;> simp only [LeadB, leadSteps] <;> omega
        · simp only [LeadB]; omega
      · simp only [LeadB]; omega
    · -- conditional
      intro fr d ts
      simp only [conditionalI]
      split
      · simp only [LeadB]; omega
      · rename_i d' hn
        have hCl := iCl fr d' [] (.ident wIf) ts
        simp only [LeadB] at hCl ⊢
        rcases hres : (clausesI L M n fr d' [] (Tok.ident wIf :: ts)).res with k | ⟨e, r⟩ <;>
          simp only [hres] at hCl ⊢ <;> omega
    · -- clauses
      intro fr d acc x ts
      simp only [clausesI, List.tail_cons]
      have hx := size_cons x ts
      have hx1 := size_one_pos x
      have hE := iE (fr + 1) d ts
      simp only [LeadB] at hE
      rcases hres : (expressionI L M n (fr + 1) d ts).res with k | ⟨c, r1⟩ <;>
        simp only [hres] at hE ⊢
      · simp only [LeadB]; omega
      · have hlc := leadSteps_pos c
        have hB := iB (fr + 1) d r1
        simp only [PlainB] at hB
        rcases hres2 : (blockI L M n (fr + 1) d r1).res with k | ⟨bt, r2⟩ <;>
          simp only [hres2] at hB ⊢
        · simp only [LeadB]; omega
        · split
          · rename_i w r3
            have h3 : size (Tok.ident w :: r3) = size r3 + 1 := by simp [size]
            split
            · split
              · rename_i hif
                obtain ⟨r3', rfl⟩ := isWord_if hif
                have hCl := iCl fr d (acc ++ [(c, bt)]) (.ident wIf) r3'
                simp only [LeadB] at hCl ⊢
                rcases hres3 : (clausesI L M n fr d (acc ++ [(c, bt)]) (Tok.ident wIf :: r3')).res
                  with k | ⟨e, r⟩ <;> simp only [hres3] at hCl ⊢ <;> omega
              · have hO := iB (fr + 1) d r3
                simp only [PlainB] at hO
                rcases hres3 : (blockI L M n (fr + 1) d r3).res with k | ⟨o, r4⟩ <;>
                  simp only [hres3] at hO ⊢ <;> simp only [LeadB, leadSteps] <;> omega
            · simp only [LeadB]; omega
          · simp only [LeadB]; omega

/-- T6. For any `L`, `M`, fuel and stream, at most `8 * size ts + 2` steps of the model's counter. -/
theorem body_steps (n : Nat) (ts : List Tok) : (bodyI L M n ts).steps ≤ 8 * size ts + 2 := by
  have h := (stepsAt (L := L) (M := M) n).1 1 0 ts
  simp only [PlainB] at h
  simp only [bodyI]
  split at h <;> omega

end VavFragment
