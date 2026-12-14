import DependentPayload.Sequential.Bounds

/-! Construction has its own chronological allowance; effect work is untouched. -/

namespace DependentPayload.Sequential.Substitution

open Aeneas Aeneas.Std Result dependent_sequential

abbrev Build (A : Type) := core.result.Result A substitution.Error × Usize

def andThen {A B : Type} (r : Build A) (f : A → Usize → Build B) : Build B :=
  match r with
  | (.Ok a, remaining) => f a remaining
  | (.Err e, remaining) => (.Err e, remaining)

def enterModel (depth remaining : Usize) : Build Usize :=
  match Dispatcher.enterModel depth remaining with
  | (.Ok d, after) => (.Ok d, after)
  | (.Err e, after) => (.Err (.Build e), after)

def copyModel (g : vav_core.core.Term) (depth remaining : Usize) : Build vav_core.core.Term :=
  andThen (enterModel depth remaining) fun d after =>
    match g with
    | .Literal _ | .Parameter _ => (.Ok g, after)
    | .Choose c y n => andThen (copyModel c d after) fun c after =>
        andThen (copyModel y d after) fun y after =>
        andThen (copyModel n d after) fun n after => (.Ok (.Choose c y n), after)

def termModel (g : vav_core.core.Term) (replacements : Slice vav_core.core.Term)
    (depth remaining : Usize) : Build vav_core.core.Term :=
  andThen (enterModel depth remaining) fun d after =>
    match g with
    | .Literal _ => (.Ok g, after)
    | .Parameter index => match replacements.val[index.val]? with
      | none => (.Err (.Build .Parameter), after)
      | some replacement => copyModel replacement depth after
    | .Choose c y n => andThen (termModel c replacements d after) fun c after =>
        andThen (termModel y replacements d after) fun y after =>
        andThen (termModel n replacements d after) fun n after => (.Ok (.Choose c y n), after)

def sourceModel (s : Source) (replacements : Slice vav_core.core.Term)
    (depth remaining : Usize) : Build Source :=
  andThen (enterModel depth remaining) fun d after =>
    match s with
    | .Identity | .Collect _ _ | .Select _ | .Advance => (.Ok s, after)
    | .Sequence p q => andThen (sourceModel p replacements d after) fun p after =>
        andThen (sourceModel q replacements d after) fun q after => (.Ok (.Sequence p q), after)
    | .Branch g p q => andThen (termModel g replacements d after) fun g after =>
        andThen (sourceModel p replacements d after) fun p after =>
        andThen (sourceModel q replacements d after) fun q after => (.Ok (.Branch g p q), after)

theorem enter_exact (depth remaining : Usize) :
    substitution.enter depth remaining = ok (enterModel depth remaining) := by
  rw [substitution.enter, dispatcher.enter, Dispatcher.enter_exact]
  unfold enterModel
  rcases Dispatcher.enterModel depth remaining with ⟨r, after⟩
  cases r <;> rfl

theorem copy_exact (g : vav_core.core.Term) (depth remaining : Usize) :
    substitution.copy_term g depth remaining = ok (copyModel g depth remaining) := by
  induction g generalizing depth remaining with
  | Literal | Parameter =>
      rw [substitution.copy_term, copyModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r <;> rfl
  | Choose c y n ihc ihy ihn =>
      rw [substitution.copy_term, copyModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases hc : copyModel c d after with ⟨rc, sc⟩
          rcases hy : copyModel y d sc with ⟨ry, sy⟩
          rcases hn : copyModel n d sy with ⟨rn, sn⟩
          cases rc <;> cases ry <;> cases rn <;>
            simp [andThen, ihc, ihy, ihn, hc, hy, hn, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem term_exact (g : vav_core.core.Term) (replacements : Slice vav_core.core.Term) (depth remaining : Usize) :
    substitution.term g replacements depth remaining = ok (termModel g replacements depth remaining) := by
  induction g generalizing depth remaining with
  | Literal =>
      rw [substitution.term, termModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r <;> rfl
  | Parameter index =>
      rw [substitution.term, termModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          simp only [andThen, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
            core.slice.Slice.get, core.slice.index.Usize.get, Slice.getElem?_Usize_eq]
          split <;> simp_all [copy_exact]
  | Choose c y n ihc ihy ihn =>
      rw [substitution.term, termModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases hc : termModel c replacements d after with ⟨rc, sc⟩
          rcases hy : termModel y replacements d sc with ⟨ry, sy⟩
          rcases hn : termModel n replacements d sy with ⟨rn, sn⟩
          cases rc <;> cases ry <;> cases rn <;>
            simp [andThen, ihc, ihy, ihn, hc, hy, hn, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem source_exact (s : Source) (replacements : Slice vav_core.core.Term) (depth remaining : Usize) :
    substitution.source s replacements depth remaining = ok (sourceModel s replacements depth remaining) := by
  induction s generalizing depth remaining with
  | Identity | Collect | Select | Advance =>
      rw [substitution.source, sourceModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r <;> rfl
  | Sequence p q ihp ihq =>
      rw [substitution.source, sourceModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases hp : sourceModel p replacements d after with ⟨rp, sp⟩
          rcases hq : sourceModel q replacements d sp with ⟨rq, sq⟩
          cases rp <;> cases rq <;>
            simp [andThen, ihp, ihq, hp, hq, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  | Branch g p q ihp ihq =>
      rw [substitution.source, sourceModel, enter_exact]
      rcases enterModel depth remaining with ⟨r, after⟩
      cases r with
      | Err e => rfl
      | Ok d =>
          rcases hg : termModel g replacements d after with ⟨rg, sg⟩
          rcases hp : sourceModel p replacements d sg with ⟨rp, sp⟩
          rcases hq : sourceModel q replacements d sp with ⟨rq, sq⟩
          cases rg <;> cases rp <;> cases rq <;>
            simp [andThen, term_exact, ihp, ihq, hg, hp, hq, core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem andThen_ok {A B : Type} (r : Build A) (f : A → Usize → Build B) (b : B) (after : Usize) :
    andThen r f = (.Ok b, after) ↔ ∃ a middle, r = (.Ok a, middle) ∧ f a middle = (.Ok b, after) := by
  rcases r with ⟨r, s⟩
  cases r <;> simp [andThen]

end DependentPayload.Sequential.Substitution

/-- info: 'DependentPayload.Sequential.Substitution.enter_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.enter_exact
/-- info: 'DependentPayload.Sequential.Substitution.copy_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.copy_exact
/-- info: 'DependentPayload.Sequential.Substitution.term_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.term_exact
/-- info: 'DependentPayload.Sequential.Substitution.source_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.source_exact
/-- info: 'DependentPayload.Sequential.Substitution.andThen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.andThen_ok
