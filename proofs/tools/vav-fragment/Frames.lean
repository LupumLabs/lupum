import Fuel

/-!
# T2: native frames

The instrumented copy computes the parser's result (`sameAt`, `bodyI_res`), and the deepest
native frame it enters, refusals included, is at most `7 * M`.

Frames counted: one per call of `block`, `tail`, `expression`, `chains`, `unary`,
`atom`, `conditional` (the seven Rust functions); the root `block` is frame 1. Loop
iterations (`chains`, the `else if` loop, `!` runs, `unwrap`, `leads`) add none.

Invariant: a call at level `d` runs at frame at most `7 d + k`, with `k` = 1 for
`block`, 2 `tail`, 3 `expression`, 4 `chains`, 5 `unary`, 6 `atom`, 7 `conditional`
(at the `If`'s own level); the clause loop runs at its `conditional`'s frame, at
most `7 d` for its inner level `d`. Every level entered is below `M`.
-/

namespace VavFragment

variable {L : List Tok → Expr → Bool} {M : Nat}

/-! ## The instrumented copy computes the parser -/

def SameAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ fr d ts, (blockI L M n fr d ts).res = block L M n d ts) ∧
  (∀ fr d ts, (tailI L M n fr d ts).res = tail L M n d ts) ∧
  (∀ fr d ts, (expressionI L M n fr d ts).res = expression L M n d ts) ∧
  (∀ fr d dis con ts, (chainsI L M n fr d dis con ts).res = chains L M n d dis con ts) ∧
  (∀ fr d ts, (unaryI L M n fr d ts).res = unary L M n d ts) ∧
  (∀ fr d ts, (atomI L M n fr d ts).res = atom L M n d ts) ∧
  (∀ fr d ts, (conditionalI L M n fr d ts).res = conditional L M n d ts) ∧
  (∀ fr d acc ts, (clausesI L M n fr d acc ts).res = clauses L M n d acc ts)

theorem sameAt : ∀ n, SameAt L M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [blockI, block, tailI,
      tail, expressionI, expression, chainsI, chains, unaryI, unary, atomI, atom, conditionalI,
      conditional, clausesI, clauses]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro fr d ts
      simp only [blockI, block]
      split <;> simp [iT]
    · intro fr d ts
      rw [tailI.eq_def, tail.eq_def]; dsimp only
      split
      · split <;> simp [iI, iE]
      · simp [iA]
      · rw [iA]; split
        · split <;> simp [iC]
        · rfl
      · simp [iE]
    · intro fr d ts
      simp only [expressionI, expression]
      rw [iU]; split
      · simp [iC]
      · rfl
    · intro fr d dis con ts
      rw [chainsI.eq_def, chains.eq_def]; dsimp only
      split
      · rw [iU]; split
        · simp [iC]
        · rfl
      · rw [iU]; split
        · simp [iC]
        · rfl
      · rfl
    · intro fr d ts
      simp only [unaryI, unary, iA]
    · intro fr d ts
      rw [atomI.eq_def, atom.eq_def]; dsimp only
      split
      · split
        · simp [iI]
        · split
          · rfl
          · split
            · rfl
            · split <;> rfl
      · split
        · split
          · rfl
          · simp [iE]
        · split
          · rfl
          · simp [iE]
        · split
          · rfl
          · simp [iB]
        · rfl
      · rfl
    · intro fr d ts
      simp only [conditionalI, conditional]
      split
      · rfl
      · simp [iCl]
    · intro fr d acc ts
      simp only [clausesI, clauses]
      rw [iE]; split
      · rfl
      · rw [iB]; split
        · rfl
        · split
          · split
            · split
              · simp [iCl]
              · simp [iB]
            · rfl
          · rfl

theorem bodyI_res (n : Nat) (ts : List Tok) :
    (bodyI L M n ts).res = match bodyF L M n ts with
      | .ok e => .ok (e, [])
      | .error k => .error k := by
  simp only [bodyI, bodyF, (sameAt n).1]
  split <;> rfl

/-! ## The frame bound -/

/-- What each function's frame peak obeys. -/
def PeakAt (L : List Tok → Expr → Bool) (M n : Nat) : Prop :=
  (∀ fr d ts, d < M → fr ≤ 7 * d + 1 → (blockI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d ts, d < M → fr ≤ 7 * d + 2 → (tailI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d ts, d < M → fr ≤ 7 * d + 3 → (expressionI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d dis con ts, d < M → fr ≤ 7 * d + 4 → (chainsI L M n fr d dis con ts).peak ≤ 7 * M) ∧
  (∀ fr d ts, d < M → fr ≤ 7 * d + 5 → (unaryI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d ts, d < M → fr ≤ 7 * d + 6 → (atomI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d ts, d < M → fr ≤ 7 * d + 7 → (conditionalI L M n fr d ts).peak ≤ 7 * M) ∧
  (∀ fr d acc ts, d < M → fr ≤ 7 * d → (clausesI L M n fr d acc ts).peak ≤ 7 * M)

theorem peakAt : ∀ n, PeakAt L M n := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [blockI, tailI,
      expressionI, chainsI, unaryI, atomI, conditionalI, clausesI]
  | succ n ih =>
    obtain ⟨iB, iT, iE, iC, iU, iA, iI, iCl⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro fr d ts hd hf
      simp only [blockI]
      split
      · simp; omega
      · rename_i g rest _
        have := iT (fr + 1) d g hd (by omega)
        simp only [Nat.max_le]; omega
    · intro fr d ts hd hf
      have hI := iI (fr + 1) d ts hd (by omega)
      have hE := iE (fr + 1) d ts hd (by omega)
      have hA := iA (fr + 1) d ts hd (by omega)
      rw [tailI.eq_def]; dsimp only
      split
      · split
        · simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · simp only [Nat.max_le]; omega
      · split
        · rename_i a rest _
          split
          · simp only [Nat.max_le]; omega
          · have := iC (fr + 1) d [] [a] rest hd (by omega)
            simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · simp only [Nat.max_le]; omega
    · intro fr d ts hd hf
      simp only [expressionI]
      have := iU (fr + 1) d ts hd (by omega)
      split
      · rename_i u rest _
        have := iC (fr + 1) d [] [u] rest hd (by omega)
        simp only [Nat.max_le]; omega
      · simp only [Nat.max_le]; omega
    · intro fr d dis con ts hd hf
      rw [chainsI.eq_def]; dsimp only
      split
      · rename_i s rest
        have := iU (fr + 1) d rest hd (by omega)
        split
        · rename_i u rest' _
          have := iC fr d dis (con ++ [u]) rest' hd (by omega)
          simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · rename_i s rest
        have := iU (fr + 1) d rest hd (by omega)
        split
        · rename_i u rest' _
          have := iC fr d (dis ++ [chain .and con]) [u] rest' hd (by omega)
          simp only [Nat.max_le]; omega
        · simp only [Nat.max_le]; omega
      · simp; omega
    · intro fr d ts hd hf
      simp only [unaryI]
      have := iA (fr + 1) d (bangs ts).2 hd (by omega)
      simp only [Nat.max_le]; omega
    · intro fr d ts hd hf
      have hI := iI (fr + 1) d ts hd (by omega)
      have hB := fun h => iB (fr + 1) (d + 1) ts h (by omega)
      rw [atomI.eq_def]; dsimp only
      split
      · split
        ·           simp only [Nat.max_le]; omega
        · split
          · simp; omega
          · split
            · simp; omega
            · split <;> (simp; omega)
      · rename_i δ g rest
        split
        · split
          · simp; omega
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            have := iE (fr + 1) (d + 1) g hlt (by omega)
            simp only [Nat.max_le]; omega
        · split
          · simp; omega
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            have := iE (fr + 1) (d + 1) g hlt (by omega)
            simp only [Nat.max_le]; omega
        · split
          · simp; omega
          · rename_i d' hn
            obtain ⟨hlt, rfl⟩ := nested_ok hn
            have := hB hlt
            simp only [Nat.max_le]; omega
        · simp; omega
      · simp; omega
    · intro fr d ts hd hf
      simp only [conditionalI]
      split
      · simp; omega
      · rename_i d' hn
        obtain ⟨hlt, rfl⟩ := nested_ok hn
        have := iCl fr (d + 1) [] ts hlt (by omega)
        simp only [Nat.max_le]; omega
    · intro fr d acc ts hd hf
      simp only [clausesI]
      have h1 := iE (fr + 1) d ts.tail hd (by omega)
      split
      · simp only [Nat.max_le]; omega
      · rename_i c r1 _
        have h2 := iB (fr + 1) d r1 hd (by omega)
        split
        · simp only [Nat.max_le]; omega
        · rename_i bt r2 _
          split
          · rename_i w r3 _
            split
            · split
              · have h3 := iCl fr d (acc ++ [(c, bt)]) r3 hd hf
                simp only [Nat.max_le]; omega
              · have h3 := iB (fr + 1) d r3 hd (by omega)
                simp only [Nat.max_le]; omega
            · simp only [Nat.max_le]; omega
          · simp only [Nat.max_le]; omega

/-- T2. For every stream, accepted or refused, and either reading of `leads`, the
deepest native frame of the seven recursive functions is at most `7 * M`. -/
theorem body_frames (hM : 0 < M) (n : Nat) (ts : List Tok) : (bodyI L M n ts).peak ≤ 7 * M := by
  simp only [bodyI]
  exact (peakAt n).1 1 0 ts hM (by omega)

end VavFragment
