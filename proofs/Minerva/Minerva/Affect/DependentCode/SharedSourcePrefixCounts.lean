import Minerva.Affect.DependentCode.SharedSourceMultiplicity
import Minerva.Affect.DependentCode.SharedSourceNavigation
import Minerva.Affect.DependentCode.NestedSuppliedPrefix

/-! Anchored counts follow the actual retained prefix. Cardinalities do not
select a continuation or authorize a foreign source. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested
open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

theorem Source.prefixContext_eq (source : Source) (fuel index : Nat)
    (bound : index + fuel = source.levels.length) (ctx : Context)
    (same : ctx = source.contextAt index) (depth : Nat) (within : depth ≤ fuel) :
    ((source.codeFrom fuel index).prefix depth).finalContext ctx = source.contextAt (index + depth) := by
  induction depth generalizing fuel index ctx with
  | zero =>
      cases fuel <;> simpa only [Source.codeFrom, Code.prefix, Code.finalContext, Nat.add_zero] using same
  | succ depth ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have live : index < source.levels.length := by omega
          have sameNext : ctx ++ [(source.levelRecord index).declaration.field] = source.contextAt (index + 1) := by
            rw [same, source.contextAt_succ index _ (source.levelRecord_lookup index live)]
          have result := ih fuel (index + 1) (by omega) _ sameNext (by omega)
          simpa only [Source.codeFrom, Code.prefix, Code.finalContext, Decl.field, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using result

/-- Read the original plan and full site word at every prefix step. -/
noncomputable def Source.cursorAfter (source : Source) (valid : source.Valid) :
    (depth fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) →
    depth ≤ fuel →
    ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token →
      Cursor source (index + depth)
  | 0, _, _, _, _, _, cursor, _, _, _ => cursor
  | _ + 1, 0, _, _, _, _, _, _, within, _ => by omega
  | depth + 1, fuel + 1, index, bound, ctx, same, cursor, snapshot, within, parent => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      let formed : level.Valid ctx := same ▸ valid.levels index level (source.levelRecord_lookup index live)
      let menu := (cursor.callData valid live).menu
      let nextSnapshot := Nested.extendAt (level.declaration.originFormed formed.declaration)
        (level.actualFormed formed menu) snapshot parent.1
      have nextContext : ctx ++ [level.declaration.field] = source.contextAt (index + 1) := by
        rw [same, source.contextAt_succ index level (source.levelRecord_lookup index live)]
      exact cast (congrArg (Cursor source) (show (index + 1) + depth = index + (depth + 1) by omega))
        (source.cursorAfter valid depth fuel (index + 1) (by omega) _ nextContext
          (cursor.advance valid live parent.1) nextSnapshot (by omega) parent.2)

/-- The existing closure carrier retains the exact whole prefix snapshot. -/
noncomputable def Source.prefixClosure (source : Source) (valid : source.Valid)
    (depth fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (within : depth ≤ fuel)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token) :
    Closure source (index + depth) :=
  ⟨source.cursorAfter valid depth fuel index bound ctx same cursor snapshot within parent,
    cast (congrArg LawfulPackets (source.prefixContext_eq fuel index bound ctx same depth within))
      (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).final parent)⟩

theorem Source.cursorAfter_zero (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take 0).Token) :
    source.cursorAfter valid 0 fuel index bound ctx same cursor snapshot (Nat.zero_le _) parent = cursor := rfl

theorem Source.cursorAfter_one (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + (fuel + 1) = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx)
    (parent : ((source.denoteFrom valid (fuel + 1) index bound ctx same cursor snapshot).take 1).Token) :
    source.cursorAfter valid 1 (fuel + 1) index bound ctx same cursor snapshot (by omega) parent =
      cursor.advance valid (by omega) parent.1 := rfl

theorem Source.prefixClosure_snapshot (source : Source) (valid : source.Valid)
    (depth fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (within : depth ≤ fuel)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token) :
    HEq (source.prefixClosure valid depth fuel index bound ctx same cursor snapshot within parent).snapshot
      (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).final parent) :=
  cast_heq _ _

private theorem denoteFrom_heq (source : Source) (valid : source.Valid)
    {firstFuel secondFuel firstIndex secondIndex : Nat}
    {firstBound : firstIndex + firstFuel = source.levels.length}
    {secondBound : secondIndex + secondFuel = source.levels.length}
    {firstCtx secondCtx : Context}
    {firstSame : firstCtx = source.contextAt firstIndex}
    {secondSame : secondCtx = source.contextAt secondIndex}
    {firstCursor : Cursor source firstIndex} {secondCursor : Cursor source secondIndex}
    {firstSnapshot : LawfulPackets firstCtx} {secondSnapshot : LawfulPackets secondCtx}
    (fuelEq : firstFuel = secondFuel) (indexEq : firstIndex = secondIndex)
    (ctxEq : firstCtx = secondCtx) (cursorEq : HEq firstCursor secondCursor)
    (snapshotEq : HEq firstSnapshot secondSnapshot) :
    HEq (source.denoteFrom valid firstFuel firstIndex firstBound firstCtx firstSame firstCursor firstSnapshot)
      (source.denoteFrom valid secondFuel secondIndex secondBound secondCtx secondSame secondCursor secondSnapshot) := by
  cases fuelEq
  cases indexEq
  cases ctxEq
  cases cursorEq
  cases snapshotEq
  rfl

/-- The residual is the actual source denotation at the cursor read from those same prefix sites. -/
theorem Source.after_denoteFrom (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat) (within : depth ≤ fuel)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token) :
    HEq ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).after depth parent)
      (source.denoteFrom valid (fuel - depth) (index + depth) (by omega)
        (((source.codeFrom fuel index).prefix depth).finalContext ctx)
        (source.prefixContext_eq fuel index bound ctx same depth within)
        (source.cursorAfter valid depth fuel index bound ctx same cursor snapshot within parent)
        (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).final parent)) := by
  induction depth generalizing fuel index ctx with
  | zero => cases fuel <;> rfl
  | succ depth ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have live : index < source.levels.length := by omega
          let level := source.levelRecord index
          let formed : level.Valid ctx := same ▸ valid.levels index level (source.levelRecord_lookup index live)
          have nextContext : ctx ++ [level.declaration.field] = source.contextAt (index + 1) := by
            rw [same, source.contextAt_succ index level (source.levelRecord_lookup index live)]
          have result := ih fuel (index + 1) (by omega) _ nextContext
            (cursor.advance valid live parent.1)
            (Nested.extendAt (level.declaration.originFormed formed.declaration)
              (level.actualFormed formed (cursor.callData valid live).menu) snapshot parent.1)
            (by omega) parent.2
          apply result.trans
          apply denoteFrom_heq source valid (by omega) (by omega) (by rfl)
          · exact (cast_heq _ _).symm
          · rfl

theorem Source.after_active_length (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat) (within : depth ≤ fuel)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token)
    (extra endpoint : Nat) :
    ((((source.denoteFrom valid fuel index bound ctx same cursor snapshot).after depth parent).take extra).bank.query endpoint).length =
      source.activeProduct (index + depth) extra endpoint := by
  induction depth generalizing fuel index ctx with
  | zero =>
      cases fuel with
      | zero =>
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_zero] using
            source.denoteFrom_active_length valid 0 index bound ctx same cursor snapshot extra endpoint
      | succ fuel =>
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_zero] using
            source.denoteFrom_active_length valid (fuel + 1) index bound ctx same cursor snapshot extra endpoint
  | succ depth ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have live : index < source.levels.length := by omega
          let level := source.levelRecord index
          let formed : level.Valid ctx := same ▸ valid.levels index level (source.levelRecord_lookup index live)
          have nextContext : ctx ++ [level.declaration.field] = source.contextAt (index + 1) := by
            rw [same, source.contextAt_succ index level (source.levelRecord_lookup index live)]
          have result := ih fuel (index + 1) (by omega) _ nextContext
            (cursor.advance valid live parent.1)
            (Nested.extendAt (level.declaration.originFormed formed.declaration)
              (level.actualFormed formed (cursor.callData valid live).menu) snapshot parent.1)
            (by omega) parent.2
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm] using result

theorem Source.after_length (source : Source) (valid : source.Valid)
    (fuel index : Nat) (bound : index + fuel = source.levels.length)
    (ctx : Context) (same : ctx = source.contextAt index) (cursor : Cursor source index)
    (snapshot : LawfulPackets ctx) (depth : Nat) (within : depth ≤ fuel)
    (parent : ((source.denoteFrom valid fuel index bound ctx same cursor snapshot).take depth).Token)
    (extra : Nat) :
    (((source.denoteFrom valid fuel index bound ctx same cursor snapshot).after depth parent).take extra).bank.length =
      source.multiplicityProduct (index + depth) extra := by
  induction depth generalizing fuel index ctx with
  | zero =>
      cases fuel with
      | zero =>
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_zero] using
            source.denoteFrom_length valid 0 index bound ctx same cursor snapshot extra
      | succ fuel =>
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_zero] using
            source.denoteFrom_length valid (fuel + 1) index bound ctx same cursor snapshot extra
  | succ depth ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          have live : index < source.levels.length := by omega
          let level := source.levelRecord index
          let formed : level.Valid ctx := same ▸ valid.levels index level (source.levelRecord_lookup index live)
          have nextContext : ctx ++ [level.declaration.field] = source.contextAt (index + 1) := by
            rw [same, source.contextAt_succ index level (source.levelRecord_lookup index live)]
          have result := ih fuel (index + 1) (by omega) _ nextContext
            (cursor.advance valid live parent.1)
            (Nested.extendAt (level.declaration.originFormed formed.declaration)
              (level.actualFormed formed (cursor.callData valid live).menu) snapshot parent.1)
            (by omega) parent.2
          simpa only [Source.denoteFrom, Supplied.after, Nat.add_assoc, Nat.add_left_comm,
            Nat.add_comm] using result

/-- Full descendant cardinality at the saturated target cut, including targets before the anchor. -/
theorem Source.anchored_length (source : Source) (valid : source.Valid)
    (depth : Nat) (within : depth ≤ source.levels.length)
    (parent : ((source.denote valid).take depth).Token) (target : Nat) :
    ((source.denote valid).descendants depth (min target source.levels.length) parent).length =
      if min target source.levels.length < depth then 0 else
        source.multiplicityProduct depth (min target source.levels.length - depth) := by
  rw [Supplied.descendants_length]
  split
  · rfl
  · simpa only [Source.denote, Nat.zero_add] using
      source.after_length valid source.levels.length 0 (by omega) initialContext rfl
        (Cursor.initial source valid) (source.seed.snapshot valid.seed) depth within parent
        (min target source.levels.length - depth)

/-- Timed counts use the original prefix's actual accumulated release, independently of the factors. -/
theorem Source.anchored_active_length (source : Source) (valid : source.Valid)
    (depth : Nat) (within : depth ≤ source.levels.length)
    (parent : ((source.denote valid).take depth).Token) (target endpoint : Nat) :
    ((source.denote valid).timedDescendants depth (min target source.levels.length) endpoint parent).length =
      if min target source.levels.length < depth then 0 else
        if ((source.denote valid).take depth).release parent ≤ endpoint then
          source.activeProduct depth (min target source.levels.length - depth) endpoint else 0 := by
  rw [Supplied.timedDescendants_length]
  split
  · rfl
  · split
    · simpa only [Source.denote, Nat.zero_add] using
        source.after_active_length valid source.levels.length 0 (by omega) initialContext rfl
          (Cursor.initial source valid) (source.seed.snapshot valid.seed) depth within parent
          (min target source.levels.length - depth) endpoint
    · rfl

end Minerva.Affect.DependentCode.SharedSource

/- Exact public declaration axiom guards. -/

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.prefixContext_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.prefixContext_eq

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.prefixClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.prefixClosure

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter_zero

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.cursorAfter_one

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.prefixClosure_snapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.prefixClosure_snapshot

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.after_denoteFrom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.after_denoteFrom

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.after_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.after_active_length

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.after_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.after_length

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.anchored_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.anchored_length

/--
info: 'Minerva.Affect.DependentCode.SharedSource.Source.anchored_active_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.anchored_active_length
