import ExactHistory.Validation

/-! Total charged scans shared by table validation and physical replay. -/

namespace ExactHistory.BudgetScan

open Aeneas Aeneas.Std Result ControlFlow WP

variable {E : Type}

def Checked (r : core.result.Result Std.Usize E) (P : Prop) (work budget : ℕ) : Prop :=
  match r with
  | .Ok remaining => P ∧ work + remaining.val = budget
  | .Err _ => ¬(P ∧ work ≤ budget)

def work (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => work extra n + 1 + extra n

theorem work_mono (extra : ℕ → ℕ) : Monotone (work extra) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [work]
  omega

def body (exhausted : E) (n : Std.Usize)
    (test : Std.Usize → Std.Usize → Result (core.result.Result Std.Usize E))
    (remaining i : Std.Usize) :
    Result (ControlFlow (Std.Usize × Std.Usize) (core.result.Result Std.Usize E)) :=
  if i < n then
    if remaining = 0#usize then ok (done (.Err exhausted))
    else (remaining - 1#usize) >>= fun rem => test i rem >>= fun r =>
      match r with
      | .Err e => ok (done (.Err e))
      | .Ok rest => (i + 1#usize) >>= fun next => ok (cont (rest, next))
  else ok (done (.Ok remaining))

theorem scan (exhausted : E) (n budget : Std.Usize) (P : ℕ → Prop) (extra : ℕ → ℕ)
    (test : Std.Usize → Std.Usize → Result (core.result.Result Std.Usize E))
    (tested : ∀ i remaining, i.val < n.val → ∃ r, test i remaining = ok r ∧
      Checked r (P i.val) (extra i.val) remaining.val) :
    ∃ r, loop (fun (remaining, i) => body exhausted n test remaining i) (budget, 0#usize) = ok r ∧
      Checked r (∀ j, j < n.val → P j) (work extra n.val) budget.val := by
  let inv := fun p : Std.Usize × Std.Usize => p.2.val ≤ n.val ∧
    (∀ j, j < p.2.val → P j) ∧ work extra p.2.val + p.1.val = budget.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => n.val - p.2.val)
  · rintro ⟨remaining, i⟩ ⟨hi, prior, spent⟩
    dsimp at hi prior spent ⊢
    rw [body]
    by_cases hlt : i.val < n.val
    · have hn : i < n := hlt
      have total := work_mono extra (show i.val + 1 ≤ n.val by omega)
      simp only [hn, if_pos]
      by_cases hz : remaining = 0#usize
      · simp only [hz, if_pos, spec_ok, Checked]
        intro valid
        simp only [hz] at spent
        norm_num at spent
        simp only [work] at total
        omega
      · simp only [hz]
        obtain ⟨rem, hrem, hv⟩ := spec_imp_exists
          (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
        have hv' : rem.val = remaining.val - 1 := by simpa using hv.1
        rw [hrem]
        simp only [bind_tc_ok]
        obtain ⟨r, hr, hp⟩ := tested i rem hlt
        rw [hr]
        simp only [bind_tc_ok]
        cases r with
        | Err e =>
            simp only [Checked] at hp ⊢
            rintro ⟨valid, enough⟩
            apply hp
            refine ⟨valid i.val hlt, ?_⟩
            simp only [work] at total
            omega
        | Ok rest =>
            obtain ⟨valid, cost⟩ := hp
            obtain ⟨next, hnext, hn⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
            have hn' : next.val = i.val + 1 := by simpa using hn
            rw [hnext]
            simp only [bind_tc_ok]
            dsimp! only [inv]
            refine ⟨⟨by change next.val ≤ n.val; omega, ?_, ?_⟩,
              by change n.val - next.val < n.val - i.val; omega⟩
            · intro j hj
              dsimp at hj
              by_cases old : j < i.val
              · exact prior j old
              · have : j = i.val := by omega
                simpa [this] using valid
            · dsimp
              rw [hn', work]
              have nonzero : remaining.val ≠ 0 := by simpa using hz
              omega
    · have hn : ¬i < n := hlt
      simp only [hn, Checked]
      have equal : i.val = n.val := by omega
      exact ⟨fun j hj => prior j (by omega), by simpa [equal] using spent⟩
  · exact ⟨by simp, by simp, by simp [work]⟩

def chain (first : Result (core.result.Result Std.Usize E))
    (next : Std.Usize → Result (core.result.Result Std.Usize E)) :=
  first >>= fun r => match r with
  | .Err e => ok (.Err e)
  | .Ok remaining => next remaining

theorem checked_bind (first : Result (core.result.Result Std.Usize E))
    (next : Std.Usize → Result (core.result.Result Std.Usize E))
    (P Q : Prop) (c d budget : ℕ)
    (first_checked : ∃ r, first = ok r ∧ Checked r P c budget)
    (next_checked : ∀ remaining, ∃ r, next remaining = ok r ∧ Checked r Q d remaining.val) :
    ∃ r, chain first next = ok r ∧ Checked r (P ∧ Q) (c + d) budget := by
  obtain ⟨r, hr, hp⟩ := first_checked
  simp only [chain, hr, bind_tc_ok]
  cases r with
  | Err e =>
      refine ⟨.Err e, rfl, ?_⟩
      rintro ⟨⟨valid, _⟩, enough⟩
      exact hp ⟨valid, by omega⟩
  | Ok remaining =>
      obtain ⟨valid, cost⟩ := hp
      obtain ⟨r, hr, hq⟩ := next_checked remaining
      refine ⟨r, hr, ?_⟩
      cases r with
      | Err e =>
          rintro ⟨⟨_, valid'⟩, enough⟩
          exact hq ⟨valid', by omega⟩
      | Ok rest => exact ⟨⟨valid, hq.1⟩, by have := hq.2; omega⟩

end ExactHistory.BudgetScan

/-- info: 'ExactHistory.BudgetScan.work_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.BudgetScan.work_mono

/-- info: 'ExactHistory.BudgetScan.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.BudgetScan.scan

/-- info: 'ExactHistory.BudgetScan.checked_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ExactHistory.BudgetScan.checked_bind
