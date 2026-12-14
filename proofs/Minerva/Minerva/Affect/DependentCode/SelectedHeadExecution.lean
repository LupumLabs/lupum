import Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites

/-! The finite captured-row profile of the supplied head associator. This is
mathematical source syntax, independent of Rust or its generated carriers. -/

namespace Minerva.Affect.DependentCode.SelectedHead

open Scheduled Nested

abbrev Rows := List (Nat × Expr)

def captured (rows : Rows) : Scheduled.Code :=
  .joinCaptured (rows.map fun row => (row.1, .emit 0 row.2))

def left (a b c : Rows) : Scheduled.Code :=
  .choice (.choice (captured a) (captured b)) (captured c)

def right (a b c : Rows) : Scheduled.Code :=
  .choice (captured a) (.choice (captured b) (captured c))

/-- The coordinate names an original capture, independently of its packet value. -/
inductive Coordinate (a b c : Rows) where
  | a (index : Fin a.length)
  | b (index : Fin b.length)
  | c (index : Fin c.length)

def capturedSite (rows : Rows) (index : Fin rows.length) : Scheduled.Site (captured rows) :=
  .captured ⟨index.val, by simpa only [List.length_map] using index.isLt⟩ (by
    simpa only [List.get_eq_getElem, List.getElem_map] using
      (Scheduled.Site.emit : Scheduled.Site (.emit 0 rows[index.val].2)))

def leftSite {a b c : Rows} : Coordinate a b c → Scheduled.Site (left a b c)
  | .a index => .left (.left (capturedSite a index))
  | .b index => .left (.right (capturedSite b index))
  | .c index => .right (capturedSite c index)

def rightSite {a b c : Rows} : Coordinate a b c → Scheduled.Site (right a b c)
  | .a index => .left (capturedSite a index)
  | .b index => .right (.left (capturedSite b index))
  | .c index => .right (.right (capturedSite c index))

theorem reassociate_site {a b c : Rows} (coordinate : Coordinate a b c) :
    (left a b c).reassociateSites (leftSite coordinate) = rightSite coordinate := by
  cases coordinate <;> rfl

theorem reassociate_inverse_site {a b c : Rows} (coordinate : Coordinate a b c) :
    (left a b c).reassociateSites.symm (rightSite coordinate) = leftSite coordinate := by
  cases coordinate <;> rfl

section Supplied

def zeroToken {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    (supplied.take 0).Token :=
  match supplied with
  | .done _ => ()
  | .call _ _ _ _ _ _ _ => ()

theorem zeroToken_subsingleton {ctx : Context} {code : Nested.Code}
    {formed : Nested.Formed ctx code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied formed snapshot) : Subsingleton (supplied.take 0).Token := by
  cases supplied <;> change Subsingleton Unit <;> infer_instance

theorem zeroToken_final {ctx : Context} {code : Nested.Code}
    {formed : Nested.Formed ctx code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied formed snapshot) :
    HEq ((supplied.take 0).final (zeroToken supplied)) snapshot := by
  cases supplied <;> rfl

theorem zeroToken_release {ctx : Context} {code : Nested.Code}
    {formed : Nested.Formed ctx code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied formed snapshot) :
    (supplied.take 0).release (zeroToken supplied) = 0 := by
  cases supplied <;> rfl

private theorem sigma_first_ext {α : Type} {β : α → Type}
    (single : ∀ a, Subsingleton (β a)) (x y : Sigma β) (same : x.1 = y.1) : x = y := by
  rcases x with ⟨a, x⟩
  rcases y with ⟨b, y⟩
  dsimp at same
  subst b
  have equal : x = y := (single a).elim _ _
  cases equal
  rfl

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Nested.Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Nested.Formed (ctx ++ [⟨family, origin⟩]) continuation}
  {snapshot : LawfulPackets ctx}
  (supplied : Supplied (.call annotation prescribed body) snapshot)

/-- A head cut never asks for a complete descendant of the chosen head site. -/
def headToken (site : Scheduled.Site supplied.source.raw) : (supplied.take 1).Token :=
  (supplied.headCutView 0).symm ⟨site, zeroToken (supplied.next site)⟩

theorem headToken_final (site : Scheduled.Site supplied.source.raw) :
    HEq ((supplied.take 1).final (headToken supplied site))
      (extendAt annotation supplied.source.formed snapshot site) := by
  cases supplied with
  | call _ _ _ _ _ _ next => exact zeroToken_final (next site)

theorem headToken_release (site : Scheduled.Site supplied.source.raw) :
    (supplied.take 1).release (headToken supplied site) = site.release := by
  cases supplied with
  | call _ _ _ _ _ _ next =>
    change max site.release (((next site).take 0).release (zeroToken (next site))) = _
    rw [zeroToken_release, Nat.max_zero]

theorem headToken_transport (site : Scheduled.Site supplied.source.raw) :
    supplied.reassociateHeadTransport.cutEquiv 1 (headToken supplied site) =
      headToken supplied.reassociateHead (supplied.source.raw.reassociateSites site) := by
  apply (supplied.reassociateHeadTransport.cutEquiv 1).symm.injective
  rw [Equiv.symm_apply_apply]
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
    change (⟨site, _⟩ : (s : Scheduled.Site actual.raw) × ((next s).take 0).Token) =
      ⟨actual.raw.reassociateSites.symm (actual.raw.reassociateSites site), _⟩
    exact sigma_first_ext (fun site => zeroToken_subsingleton (next site)) _ _
      (actual.raw.reassociateSites.symm_apply_apply site).symm

theorem zeroToken_transport :
    supplied.reassociateHeadTransport.cutEquiv 0 (zeroToken supplied) =
      zeroToken supplied.reassociateHead := by
  cases supplied
  rfl

/-- The covered early cuts use the restriction of the same all-cut transport. -/
theorem headToken_restrict (site : Scheduled.Site supplied.source.raw) :
    supplied.reassociateHead.restrictCut 0 1 (by decide)
        (supplied.reassociateHeadTransport.cutEquiv 1 (headToken supplied site)) =
      supplied.reassociateHeadTransport.cutEquiv 0
        (supplied.restrictCut 0 1 (by decide) (headToken supplied site)) :=
  supplied.reassociateHeadTransport.naturality (by decide) _

end Supplied

end Minerva.Affect.DependentCode.SelectedHead

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.Rows' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.Rows

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.captured' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.captured

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.left' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.left

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.right' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.right

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.Coordinate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.Coordinate

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.capturedSite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.capturedSite

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.leftSite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.leftSite

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.rightSite' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.rightSite

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.reassociate_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.reassociate_site

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.reassociate_inverse_site' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.reassociate_inverse_site

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.zeroToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.zeroToken

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.zeroToken_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.zeroToken_subsingleton

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.zeroToken_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.zeroToken_final

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.zeroToken_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.zeroToken_release

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.headToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.headToken

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.headToken_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.headToken_final

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.headToken_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.headToken_release

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.headToken_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.headToken_transport

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.zeroToken_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.zeroToken_transport

/-- info: 'Minerva.Affect.DependentCode.SelectedHead.headToken_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SelectedHead.headToken_restrict
